from bisect import bisect_right
import os
import re
import sys


class LuaSyntaxError(Exception):
    pass


KEYWORDS = frozenset({
    "and", "break", "do", "else", "elseif", "end", "false", "for",
    "function", "if", "in", "local", "nil", "not", "or", "repeat",
    "return", "then", "true", "until", "while",
})

BLOCK_ENDERS = frozenset({"end", "else", "elseif", "until", "<eof>"})

COMPOUND_OPS = {
    "+=": "Add",
    "-=": "Sub",
    "*=": "Mul",
    "/=": "Div",
    "//=": "FloorDiv",
    "%=": "Mod",
    "^=": "Pow",
    "..=": "Concat",
}

BINOP_INFO = {
    "or": ("Or", 1, 2),
    "and": ("And", 3, 4),
    "<": ("CompareLt", 5, 6),
    ">": ("CompareGt", 5, 6),
    "<=": ("CompareLe", 5, 6),
    ">=": ("CompareGe", 5, 6),
    "~=": ("CompareNe", 5, 6),
    "==": ("CompareEq", 5, 6),
    "..": ("Concat", 8, 7),
    "+": ("Add", 9, 10),
    "-": ("Sub", 9, 10),
    "*": ("Mul", 11, 12),
    "/": ("Div", 11, 12),
    "//": ("FloorDiv", 11, 12),
    "%": ("Mod", 11, 12),
    "^": ("Pow", 16, 15),
}

UNARY_OPS = {
    "not": "Not",
    "-": "Minus",
    "#": "Len",
}

UNARY_BP = 13

_WS_RE = re.compile(rb"[ \t\r\n\v\f]+")
_LONG_OPEN_RE = re.compile(rb"\[(=*)\[")
_IDENT_RE = re.compile(rb"[A-Za-z_][A-Za-z0-9_]*")
_HEX_NUM_RE = re.compile(rb"0[xX](?:[0-9a-fA-F][0-9a-fA-F_]*(?:\.[0-9a-fA-F_]*)?|\.[0-9a-fA-F][0-9a-fA-F_]*)(?:[pP][+-]?[0-9_]+)?")
_BIN_NUM_RE = re.compile(rb"0[bB][01][01_]*")
_DEC_NUM_RE = re.compile(rb"(?:[0-9][0-9_]*(?:\.[0-9_]*)?|\.[0-9][0-9_]*)(?:[eE][+-]?[0-9_]+)?")
_THREE_PUNCT = {b"//=", b"..=", b"..."}
_TWO_PUNCT = {b"+=", b"-=", b"*=", b"/=", b"%=", b"^=", b"==", b"~=", b"<=", b">=", b"..", b"//", b"::", b"->"}
_ESC_SIMPLE = {
    ord("a"): 7,
    ord("b"): 8,
    ord("f"): 12,
    ord("n"): 10,
    ord("r"): 13,
    ord("t"): 9,
    ord("v"): 11,
    ord("\\"): 92,
    ord('"'): 34,
    ord("'"): 39,
}


def _build_line_starts(data):
    starts = [0]
    idx = data.find(b"\n", 0)
    while idx != -1:
        starts.append(idx + 1)
        idx = data.find(b"\n", idx + 1)
    return starts


def _unescape_short_string(data, pos, quote_byte):
    out = bytearray()
    n = len(data)
    while pos < n:
        b = data[pos]
        if b == quote_byte:
            return bytes(out).decode("utf-8", "surrogateescape"), pos + 1
        if b == 10 or b == 13:
            raise LuaSyntaxError("unfinished string literal at byte %d" % pos)
        if b != 92:
            j = pos + 1
            while j < n and data[j] != quote_byte and data[j] != 92 and data[j] != 10 and data[j] != 13:
                j += 1
            out.extend(data[pos:j])
            pos = j
            continue
        pos += 1
        if pos >= n:
            raise LuaSyntaxError("unfinished escape at EOF")
        eb = data[pos]
        if eb in _ESC_SIMPLE:
            out.append(_ESC_SIMPLE[eb])
            pos += 1
        elif eb == 13:
            pos += 1
            if pos < n and data[pos] == 10:
                pos += 1
            out.append(10)
        elif eb == 10:
            pos += 1
            out.append(10)
        elif 48 <= eb <= 57:
            end_d = min(pos + 3, n)
            j = pos + 1
            while j < end_d and 48 <= data[j] <= 57:
                j += 1
            val = int(data[pos:j], 10)
            if val > 255:
                raise LuaSyntaxError("decimal escape too large: %d" % val)
            out.append(val)
            pos = j
        elif eb == ord("x"):
            if pos + 3 > n:
                raise LuaSyntaxError("unfinished hex escape")
            hx = data[pos + 1:pos + 3]
            try:
                out.append(int(hx, 16))
            except ValueError:
                raise LuaSyntaxError("invalid hex escape")
            pos += 3
        elif eb == ord("u"):
            if pos + 2 >= n or data[pos + 1] != ord("{"):
                raise LuaSyntaxError("malformed unicode escape")
            close = data.find(b"}", pos + 2)
            if close == -1:
                raise LuaSyntaxError("unfinished unicode escape")
            cp = int(data[pos + 2:close], 16)
            out.extend(chr(cp).encode("utf-8", "surrogatepass"))
            pos = close + 1
        elif eb == ord("z"):
            pos += 1
            m = _WS_RE.match(data, pos)
            if m:
                pos = m.end()
        else:
            out.append(eb)
            pos += 1
    raise LuaSyntaxError("unfinished string literal at EOF")


def _parse_number_bytes(raw):
    clean = raw.replace(b"_", b"").decode("ascii")
    low = clean.lower()
    if low.startswith("0x"):
        if "." in low or "p" in low:
            v = float.fromhex(clean)
        else:
            v = int(clean, 16)
    elif low.startswith("0b"):
        v = int(clean[2:], 2)
    elif "." in low or "e" in low:
        v = float(clean)
    else:
        try:
            v = int(clean, 10)
        except ValueError:
            v = float(clean)
    if isinstance(v, float) and v.is_integer() and abs(v) <= 9007199254740992:
        return int(v)
    return v


def tokenize_luau(data):
    tokens = []
    pos = 0
    n = len(data)
    if n >= 2 and data[0:2] == b"#!":
        nl = data.find(b"\n", 2)
        pos = n if nl == -1 else nl + 1

    while pos < n:
        m = _WS_RE.match(data, pos)
        if m:
            pos = m.end()
            if pos >= n:
                break

        b = data[pos]

        if b == 45 and pos + 1 < n and data[pos + 1] == 45:
            pos += 2
            lm = _LONG_OPEN_RE.match(data, pos)
            if lm:
                closing = b"]" + lm.group(1) + b"]"
                end_c = data.find(closing, lm.end())
                if end_c == -1:
                    raise LuaSyntaxError("unfinished long comment at byte %d" % (pos - 2))
                pos = end_c + len(closing)
                continue
            nl = data.find(b"\n", pos)
            pos = n if nl == -1 else nl + 1
            continue

        if (65 <= b <= 90) or (97 <= b <= 122) or b == 95:
            im = _IDENT_RE.match(data, pos)
            end_i = im.end()
            word = data[pos:end_i].decode("latin-1")
            if word in KEYWORDS:
                tokens.append((word, word, pos, end_i))
            else:
                tokens.append(("NAME", word, pos, end_i))
            pos = end_i
            continue

        if (48 <= b <= 57) or (b == 46 and pos + 1 < n and 48 <= data[pos + 1] <= 57):
            if b == 48 and pos + 1 < n and data[pos + 1] in (88, 120):
                nm = _HEX_NUM_RE.match(data, pos)
            elif b == 48 and pos + 1 < n and data[pos + 1] in (66, 98):
                nm = _BIN_NUM_RE.match(data, pos)
            else:
                nm = _DEC_NUM_RE.match(data, pos)
            if not nm:
                raise LuaSyntaxError("malformed number at byte %d" % pos)
            end_n = nm.end()
            val = _parse_number_bytes(data[pos:end_n])
            tokens.append(("NUMBER", val, pos, end_n))
            pos = end_n
            continue

        if b == 34 or b == 39:
            sval, end_s = _unescape_short_string(data, pos + 1, b)
            tokens.append(("STRING", sval, pos, end_s))
            pos = end_s
            continue

        if b == 91 and pos + 1 < n and data[pos + 1] in (91, 61):
            lm = _LONG_OPEN_RE.match(data, pos)
            if lm:
                closing = b"]" + lm.group(1) + b"]"
                body_start = lm.end()
                end_ls = data.find(closing, body_start)
                if end_ls == -1:
                    raise LuaSyntaxError("unfinished long string at byte %d" % pos)
                if body_start < end_ls and data[body_start] == 13:
                    body_start += 1
                    if body_start < end_ls and data[body_start] == 10:
                        body_start += 1
                elif body_start < end_ls and data[body_start] == 10:
                    body_start += 1
                raw_body = data[body_start:end_ls].replace(b"\r\n", b"\n").replace(b"\r", b"\n")
                sval = raw_body.decode("utf-8", "surrogateescape")
                end_tok = end_ls + len(closing)
                tokens.append(("STRING", sval, pos, end_tok))
                pos = end_tok
                continue

        if pos + 3 <= n and data[pos:pos + 3] in _THREE_PUNCT:
            s = data[pos:pos + 3].decode("ascii")
            tokens.append((s, s, pos, pos + 3))
            pos += 3
            continue

        if pos + 2 <= n and data[pos:pos + 2] in _TWO_PUNCT:
            s = data[pos:pos + 2].decode("ascii")
            tokens.append((s, s, pos, pos + 2))
            pos += 2
            continue

        ch = chr(b)
        if ch in "+-*/%^#<>=();:,{}[].?|&":
            tokens.append((ch, ch, pos, pos + 1))
            pos += 1
            continue

        raise LuaSyntaxError("unexpected byte 0x%02x at %d" % (b, pos))

    tokens.append(("<eof>", "", n, n))
    return tokens


class Scope:
    __slots__ = ("locals", "parent")

    def __init__(self, parent=None):
        self.locals = {}
        self.parent = parent

    def define(self, name, loc_str):
        obj = {
            "luauType": None,
            "name": name,
            "isConst": False,
            "type": "AstLocal",
            "location": loc_str,
        }
        self.locals[name] = obj
        return obj

    def resolve(self, name):
        cur = self
        while cur is not None:
            if name in cur.locals:
                return cur.locals[name]
            cur = cur.parent
        return None


class Parser:
    def __init__(self, data):
        self.data = data
        self.starts = _build_line_starts(data)
        self.tokens = tokenize_luau(data)
        self.idx = 0
        self.scope = Scope(None)
        self.fn_depth = 0
        self._pos_cache = {}

    def _lc(self, byte_pos):
        c = self._pos_cache.get(byte_pos)
        if c is not None:
            return c
        line = bisect_right(self.starts, byte_pos) - 1
        col = byte_pos - self.starts[line]
        res = "%d,%d" % (line, col)
        self._pos_cache[byte_pos] = res
        return res

    def loc(self, start_b, end_b):
        return "%s - %s" % (self._lc(start_b), self._lc(end_b))

    def cur(self):
        return self.tokens[self.idx]

    def peek(self, offset=1):
        j = self.idx + offset
        if j >= len(self.tokens):
            return self.tokens[-1]
        return self.tokens[j]

    def eat(self, expected=None):
        tok = self.tokens[self.idx]
        if expected is not None and tok[0] != expected:
            raise LuaSyntaxError("expected %r, got %r (%r) at %s" % (
                expected, tok[0], tok[1], self._lc(tok[2])))
        if tok[0] != "<eof>":
            self.idx += 1
        return tok

    def match(self, kind):
        if self.tokens[self.idx][0] == kind:
            tok = self.tokens[self.idx]
            self.idx += 1
            return tok
        return None

    def push_scope(self):
        self.scope = Scope(self.scope)

    def pop_scope(self):
        self.scope = self.scope.parent

    def parse_root(self):
        stmts = self.parse_stmt_list()
        eof = self.eat("<eof>")
        root = {
            "type": "AstStatBlock",
            "location": self.loc(0, eof[2]),
            "hasEnd": True,
            "body": stmts,
        }
        return {"root": root, "commentLocations": []}

    def parse_block_scoped(self, start_b):
        self.push_scope()
        stmts = self.parse_stmt_list()
        end_b = self.cur()[2]
        self.pop_scope()
        return {
            "type": "AstStatBlock",
            "location": self.loc(start_b, end_b),
            "hasEnd": True,
            "body": stmts,
        }

    def parse_stmt_list(self):
        stmts = []
        while True:
            while self.match(";") is not None:
                pass
            tk = self.cur()[0]
            if tk in BLOCK_ENDERS:
                break
            st = self.parse_stmt()
            stmts.append(st)
            while self.match(";") is not None:
                pass
            if st["type"] in ("AstStatReturn", "AstStatBreak", "AstStatContinue"):
                break
        return stmts

    def parse_stmt(self):
        tok = self.cur()
        tk = tok[0]

        if tk == "local":
            return self.parse_local()
        if tk == "function":
            return self.parse_function_stat()
        if tk == "if":
            return self.parse_if()
        if tk == "while":
            return self.parse_while()
        if tk == "repeat":
            return self.parse_repeat()
        if tk == "for":
            return self.parse_for()
        if tk == "do":
            return self.parse_do()
        if tk == "return":
            return self.parse_return()
        if tk == "break":
            t = self.eat("break")
            return {"type": "AstStatBreak", "location": self.loc(t[2], t[3])}
        if tk == "NAME" and tok[1] == "continue":
            nxt = self.peek()[0]
            if nxt not in ("=", ",", ".", ":", "[", "(", "{", "STRING") and nxt not in COMPOUND_OPS:
                t = self.eat("NAME")
                return {"type": "AstStatContinue", "location": self.loc(t[2], t[3])}
        return self.parse_expr_or_assign_stat()

    def _eat_balanced(self, open_tk, close_tk):
        self.eat(open_tk)
        depth = 1
        while depth > 0 and self.cur()[0] != "<eof>":
            tk = self.cur()[0]
            if tk == open_tk:
                depth += 1
            elif tk == close_tk:
                depth -= 1
            self.eat()

    def _skip_type_expr(self):
        self.match("|")
        self.match("&")
        while True:
            tk = self.cur()[0]
            if tk == "(":
                self._eat_balanced("(", ")")
            elif tk == "{":
                self._eat_balanced("{", "}")
            elif tk in ("nil", "true", "false", "STRING"):
                self.eat()
            elif tk == "...":
                self.eat()
                if self.cur()[0] in ("NAME", "(", "{", "nil", "true", "false", "STRING"):
                    continue
            elif tk == "NAME":
                nt = self.eat("NAME")
                if nt[1] == "typeof" and self.cur()[0] == "(":
                    self._eat_balanced("(", ")")
                else:
                    while self.cur()[0] == "." and self.peek()[0] == "NAME":
                        self.eat(".")
                        self.eat("NAME")
                    if self.cur()[0] == "<":
                        self._eat_balanced("<", ">")
            else:
                break
            while self.match("?") is not None:
                pass
            if self.cur()[0] in ("|", "&", "->"):
                self.eat()
                continue
            break

    def _skip_optional_type(self):
        if self.match(":") is None:
            return
        self._skip_type_expr()

    def parse_local(self):
        ltok = self.eat("local")
        if self.cur()[0] == "function":
            self.eat("function")
            ntok = self.eat("NAME")
            loc_obj = self.scope.define(ntok[1], self.loc(ntok[2], ntok[3]))
            fn, end_b = self.parse_func_body(ltok[2], debugname=ntok[1], implicit_self=False)
            return {
                "type": "AstStatLocalFunction",
                "location": self.loc(ltok[2], end_b),
                "name": loc_obj,
                "func": fn,
            }

        raw_vars = []
        first_v = self.eat("NAME")
        self._skip_optional_type()
        raw_vars.append(first_v)
        end_b = first_v[3]
        while self.match(",") is not None:
            nv = self.eat("NAME")
            self._skip_optional_type()
            raw_vars.append(nv)
            end_b = nv[3]

        vals = []
        if self.match("=") is not None:
            vals, end_b = self.parse_expr_list()

        var_objs = [self.scope.define(v[1], self.loc(v[2], v[3])) for v in raw_vars]
        return {
            "type": "AstStatLocal",
            "location": self.loc(ltok[2], end_b),
            "vars": var_objs,
            "values": vals,
        }

    def parse_function_stat(self):
        ftok = self.eat("function")
        ntok = self.eat("NAME")
        base_loc = self.loc(ntok[2], ntok[3])
        resolved = self.scope.resolve(ntok[1])
        if resolved is not None:
            target = {"type": "AstExprLocal", "location": base_loc, "local": resolved}
        else:
            target = {"type": "AstExprGlobal", "location": base_loc, "global": ntok[1]}
        dname = ntok[1]
        has_self = False

        while self.match(".") is not None:
            ft = self.eat("NAME")
            dname = ft[1]
            target = {
                "type": "AstExprIndexName",
                "location": self.loc(ntok[2], ft[3]),
                "expr": target,
                "index": ft[1],
                "indexLocation": self.loc(ft[2], ft[3]),
                "op": ".",
            }

        if self.match(":") is not None:
            mt = self.eat("NAME")
            dname = mt[1]
            has_self = True
            target = {
                "type": "AstExprIndexName",
                "location": self.loc(ntok[2], mt[3]),
                "expr": target,
                "index": mt[1],
                "indexLocation": self.loc(mt[2], mt[3]),
                "op": ":",
            }

        fn, end_b = self.parse_func_body(ftok[2], debugname=dname, implicit_self=has_self)
        return {
            "type": "AstStatFunction",
            "location": self.loc(ftok[2], end_b),
            "name": target,
            "func": fn,
        }

    def parse_func_body(self, fn_start_b, debugname="", implicit_self=False):
        self.fn_depth += 1
        self.push_scope()
        self_obj = None
        if implicit_self:
            self_obj = self.scope.define("self", self.loc(fn_start_b, fn_start_b))

        lp = self.eat("(")
        args = []
        vararg = False
        vararg_loc = "0,0 - 0,0"

        if self.cur()[0] != ")":
            while True:
                if self.cur()[0] == "...":
                    vt = self.eat("...")
                    self._skip_optional_type()
                    vararg = True
                    vararg_loc = self.loc(vt[2], vt[3])
                    break
                pt = self.eat("NAME")
                self._skip_optional_type()
                args.append(self.scope.define(pt[1], self.loc(pt[2], pt[3])))
                if self.match(",") is None:
                    break

        rp = self.eat(")")
        if self.cur()[0] == ":":
            self._skip_optional_type()

        body_stmts = self.parse_stmt_list()
        end_tok = self.eat("end")
        body_blk = {
            "type": "AstStatBlock",
            "location": self.loc(rp[3], end_tok[2]),
            "hasEnd": True,
            "body": body_stmts,
        }
        self.pop_scope()
        self.fn_depth -= 1

        node = {
            "type": "AstExprFunction",
            "location": self.loc(fn_start_b, end_tok[3]),
            "attributes": [],
            "generics": [],
            "genericPacks": [],
            "args": args,
            "vararg": vararg,
            "varargLocation": vararg_loc,
            "body": body_blk,
            "functionDepth": self.fn_depth + 1,
            "debugname": debugname,
        }
        if self_obj is not None:
            node["self"] = self_obj
        return node, end_tok[3]

    def parse_if(self):
        iftok = self.eat("if")
        cond, _ = self.parse_expr(0)
        thentok = self.eat("then")
        then_blk = self.parse_block_scoped(thentok[3])

        clauses = [(iftok[2], cond, then_blk)]
        while self.cur()[0] == "elseif":
            eitok = self.eat("elseif")
            econd, _ = self.parse_expr(0)
            ethen = self.eat("then")
            eblk = self.parse_block_scoped(ethen[3])
            clauses.append((eitok[2], econd, eblk))

        else_blk = None
        if self.cur()[0] == "else":
            elsetok = self.eat("else")
            else_blk = self.parse_block_scoped(elsetok[3])

        endtok = self.eat("end")
        end_b = endtok[3]

        cur_else = else_blk
        for c_start, c_cond, c_then in reversed(clauses):
            node = {
                "type": "AstStatIf",
                "location": self.loc(c_start, end_b),
                "condition": c_cond,
                "thenbody": c_then,
                "hasThen": True,
            }
            if cur_else is not None:
                node["elsebody"] = cur_else
            cur_else = node
        return cur_else

    def parse_while(self):
        wtok = self.eat("while")
        cond, _ = self.parse_expr(0)
        dotok = self.eat("do")
        body = self.parse_block_scoped(dotok[3])
        endtok = self.eat("end")
        return {
            "type": "AstStatWhile",
            "location": self.loc(wtok[2], endtok[3]),
            "condition": cond,
            "body": body,
            "hasDo": True,
        }

    def parse_repeat(self):
        rtok = self.eat("repeat")
        self.push_scope()
        stmts = self.parse_stmt_list()
        utok = self.eat("until")
        cond, cond_end = self.parse_expr(0)
        self.pop_scope()
        body = {
            "type": "AstStatBlock",
            "location": self.loc(rtok[3], utok[2]),
            "hasEnd": True,
            "body": stmts,
        }
        return {
            "type": "AstStatRepeat",
            "location": self.loc(rtok[2], cond_end),
            "condition": cond,
            "body": body,
        }

    def parse_for(self):
        ftok = self.eat("for")
        first_v = self.eat("NAME")
        self._skip_optional_type()
        if self.match("=") is not None:
            start_e, _ = self.parse_expr(0)
            self.eat(",")
            stop_e, _ = self.parse_expr(0)
            step_e = None
            if self.match(",") is not None:
                step_e, _ = self.parse_expr(0)
            dotok = self.eat("do")
            self.push_scope()
            vobj = self.scope.define(first_v[1], self.loc(first_v[2], first_v[3]))
            stmts = self.parse_stmt_list()
            endtok = self.eat("end")
            self.pop_scope()
            body = {
                "type": "AstStatBlock",
                "location": self.loc(dotok[3], endtok[2]),
                "hasEnd": True,
                "body": stmts,
            }
            node = {
                "type": "AstStatFor",
                "location": self.loc(ftok[2], endtok[3]),
                "var": vobj,
                "from": start_e,
                "to": stop_e,
                "body": body,
                "hasDo": True,
            }
            if step_e is not None:
                node["step"] = step_e
            return node

        raw_vars = [first_v]
        while self.match(",") is not None:
            nv = self.eat("NAME")
            self._skip_optional_type()
            raw_vars.append(nv)
        self.eat("in")
        vals, _ = self.parse_expr_list()
        dotok = self.eat("do")
        self.push_scope()
        var_objs = [self.scope.define(v[1], self.loc(v[2], v[3])) for v in raw_vars]
        stmts = self.parse_stmt_list()
        endtok = self.eat("end")
        self.pop_scope()
        body = {
            "type": "AstStatBlock",
            "location": self.loc(dotok[3], endtok[2]),
            "hasEnd": True,
            "body": stmts,
        }
        return {
            "type": "AstStatForIn",
            "location": self.loc(ftok[2], endtok[3]),
            "vars": var_objs,
            "values": vals,
            "body": body,
            "hasIn": True,
            "hasDo": True,
        }

    def parse_do(self):
        dtok = self.eat("do")
        self.push_scope()
        stmts = self.parse_stmt_list()
        endtok = self.eat("end")
        self.pop_scope()
        return {
            "type": "AstStatBlock",
            "location": self.loc(dtok[2], endtok[3]),
            "hasEnd": True,
            "body": stmts,
        }

    def parse_return(self):
        rtok = self.eat("return")
        tk = self.cur()[0]
        if tk == ";" or tk in BLOCK_ENDERS:
            return {
                "type": "AstStatReturn",
                "location": self.loc(rtok[2], rtok[3]),
                "list": [],
            }
        vals, end_b = self.parse_expr_list()
        return {
            "type": "AstStatReturn",
            "location": self.loc(rtok[2], end_b),
            "list": vals,
        }

    def parse_expr_or_assign_stat(self):
        start_b = self.cur()[2]
        first, end_b = self.parse_prefix_expr()

        tk = self.cur()[0]
        if tk in COMPOUND_OPS:
            if first["type"] not in ("AstExprLocal", "AstExprGlobal", "AstExprIndexName", "AstExprIndexExpr"):
                raise LuaSyntaxError("invalid compound assignment target")
            optok = self.eat()
            rhs, rhs_end = self.parse_expr(0)
            return {
                "type": "AstStatCompoundAssign",
                "location": self.loc(start_b, rhs_end),
                "op": COMPOUND_OPS[optok[0]],
                "var": first,
                "value": rhs,
            }

        if tk in ("=", ","):
            targets = [first]
            while self.match(",") is not None:
                nx, _ = self.parse_prefix_expr()
                targets.append(nx)
            for t in targets:
                if t["type"] not in ("AstExprLocal", "AstExprGlobal", "AstExprIndexName", "AstExprIndexExpr"):
                    raise LuaSyntaxError("invalid assignment target: %s" % t["type"])
            self.eat("=")
            vals, vals_end = self.parse_expr_list()
            return {
                "type": "AstStatAssign",
                "location": self.loc(start_b, vals_end),
                "vars": targets,
                "values": vals,
            }

        if first["type"] != "AstExprCall":
            raise LuaSyntaxError("expected function call or assignment at %s" % self._lc(start_b))

        return {
            "type": "AstStatExpr",
            "location": self.loc(start_b, end_b),
            "expr": first,
        }

    def parse_expr_list(self):
        first, end_b = self.parse_expr(0)
        out = [first]
        while self.match(",") is not None:
            nx, end_b = self.parse_expr(0)
            out.append(nx)
        return out, end_b

    def parse_expr(self, min_bp=0):
        start_b = self.cur()[2]
        lhs, end_b = self.parse_nud()

        while True:
            tk = self.cur()[0]
            info = BINOP_INFO.get(tk)
            if info is None:
                break
            op_name, l_bp, r_bp = info
            if l_bp < min_bp:
                break
            self.eat()
            rhs, end_b = self.parse_expr(r_bp)
            lhs = {
                "type": "AstExprBinary",
                "location": self.loc(start_b, end_b),
                "op": op_name,
                "left": lhs,
                "right": rhs,
            }

        return lhs, end_b

    def parse_nud(self):
        tok = self.cur()
        tk = tok[0]

        if tk in UNARY_OPS:
            ut = self.eat()
            operand, end_b = self.parse_expr(UNARY_BP)
            return {
                "type": "AstExprUnary",
                "location": self.loc(ut[2], end_b),
                "op": UNARY_OPS[tk],
                "expr": operand,
            }, end_b

        if tk == "nil":
            t = self.eat("nil")
            return {"type": "AstExprConstantNil", "location": self.loc(t[2], t[3])}, t[3]
        if tk == "true":
            t = self.eat("true")
            return {"type": "AstExprConstantBool", "location": self.loc(t[2], t[3]), "value": True}, t[3]
        if tk == "false":
            t = self.eat("false")
            return {"type": "AstExprConstantBool", "location": self.loc(t[2], t[3]), "value": False}, t[3]
        if tk == "NUMBER":
            t = self.eat("NUMBER")
            return {"type": "AstExprConstantNumber", "location": self.loc(t[2], t[3]), "value": t[1]}, t[3]
        if tk == "STRING":
            t = self.eat("STRING")
            return {"type": "AstExprConstantString", "location": self.loc(t[2], t[3]), "value": t[1]}, t[3]
        if tk == "...":
            t = self.eat("...")
            return {"type": "AstExprVarargs", "location": self.loc(t[2], t[3])}, t[3]
        if tk == "function":
            ft = self.eat("function")
            fn, end_b = self.parse_func_body(ft[2], debugname="", implicit_self=False)
            return fn, end_b
        if tk == "{":
            return self.parse_table()
        if tk == "if":
            return self.parse_ifelse_expr()

        return self.parse_prefix_expr()

    def parse_ifelse_expr(self):
        ift = self.eat("if")
        cond, _ = self.parse_expr(0)
        self.eat("then")
        t_expr, _ = self.parse_expr(0)
        clauses = [(ift[2], cond, t_expr)]
        while self.cur()[0] == "elseif":
            eit = self.eat("elseif")
            ec, _ = self.parse_expr(0)
            self.eat("then")
            et, _ = self.parse_expr(0)
            clauses.append((eit[2], ec, et))
        self.eat("else")
        f_expr, end_b = self.parse_expr(0)
        cur = f_expr
        for c_start, c_cond, c_true in reversed(clauses):
            cur = {
                "type": "AstExprIfElse",
                "location": self.loc(c_start, end_b),
                "condition": c_cond,
                "trueExpr": c_true,
                "falseExpr": cur,
            }
        return cur, end_b

    def parse_prefix_expr(self):
        tok = self.cur()
        tk = tok[0]
        start_b = tok[2]

        if tk == "NAME":
            nt = self.eat("NAME")
            nloc = self.loc(nt[2], nt[3])
            resolved = self.scope.resolve(nt[1])
            if resolved is not None:
                expr = {"type": "AstExprLocal", "location": nloc, "local": resolved}
            else:
                expr = {"type": "AstExprGlobal", "location": nloc, "global": nt[1]}
            end_b = nt[3]
        elif tk == "(":
            lp = self.eat("(")
            inner, _ = self.parse_expr(0)
            rp = self.eat(")")
            expr = {
                "type": "AstExprGroup",
                "location": self.loc(lp[2], rp[3]),
                "expr": inner,
            }
            end_b = rp[3]
        else:
            raise LuaSyntaxError("unexpected token %r (%r) at %s" % (tk, tok[1], self._lc(start_b)))

        while True:
            ntk = self.cur()[0]
            if ntk == ".":
                self.eat(".")
                ft = self.eat("NAME")
                end_b = ft[3]
                expr = {
                    "type": "AstExprIndexName",
                    "location": self.loc(start_b, end_b),
                    "expr": expr,
                    "index": ft[1],
                    "indexLocation": self.loc(ft[2], ft[3]),
                    "op": ".",
                }
            elif ntk == "[":
                self.eat("[")
                idx_e, _ = self.parse_expr(0)
                rb = self.eat("]")
                end_b = rb[3]
                expr = {
                    "type": "AstExprIndexExpr",
                    "location": self.loc(start_b, end_b),
                    "expr": expr,
                    "index": idx_e,
                }
            elif ntk == ":":
                if self.peek()[0] != "NAME":
                    break
                self.eat(":")
                mt = self.eat("NAME")
                method_fn = {
                    "type": "AstExprIndexName",
                    "location": self.loc(start_b, mt[3]),
                    "expr": expr,
                    "index": mt[1],
                    "indexLocation": self.loc(mt[2], mt[3]),
                    "op": ":",
                }
                args, arg_start, end_b = self.parse_call_args()
                expr = {
                    "type": "AstExprCall",
                    "location": self.loc(start_b, end_b),
                    "func": method_fn,
                    "args": args,
                    "self": True,
                    "argLocation": self.loc(arg_start, end_b),
                }
            elif ntk in ("(", "{", "STRING"):
                args, arg_start, end_b = self.parse_call_args()
                expr = {
                    "type": "AstExprCall",
                    "location": self.loc(start_b, end_b),
                    "func": expr,
                    "args": args,
                    "self": False,
                    "argLocation": self.loc(arg_start, end_b),
                }
            else:
                break

        return expr, end_b

    def parse_call_args(self):
        tk = self.cur()[0]
        if tk == "(":
            lp = self.eat("(")
            if self.cur()[0] == ")":
                rp = self.eat(")")
                return [], lp[3], rp[3]
            args, _ = self.parse_expr_list()
            rp = self.eat(")")
            return args, lp[3], rp[3]
        if tk == "{":
            lb_pos = self.cur()[2]
            tbl, end_b = self.parse_table()
            return [tbl], lb_pos, end_b
        if tk == "STRING":
            st = self.eat("STRING")
            snode = {
                "type": "AstExprConstantString",
                "location": self.loc(st[2], st[3]),
                "value": st[1],
            }
            return [snode], st[2], st[3]
        raise LuaSyntaxError("expected function arguments at %s" % self._lc(self.cur()[2]))

    def parse_table(self):
        lb = self.eat("{")
        items = []
        while self.cur()[0] != "}":
            ntk = self.cur()[0]
            if ntk == "[":
                self.eat("[")
                kexpr, _ = self.parse_expr(0)
                self.eat("]")
                self.eat("=")
                vexpr, _ = self.parse_expr(0)
                items.append({
                    "type": "AstExprTableItem",
                    "kind": "general",
                    "key": kexpr,
                    "value": vexpr,
                })
            elif ntk == "NAME" and self.peek()[0] == "=":
                kt = self.eat("NAME")
                self.eat("=")
                vexpr, _ = self.parse_expr(0)
                items.append({
                    "type": "AstExprTableItem",
                    "kind": "record",
                    "key": {
                        "type": "AstExprConstantString",
                        "location": self.loc(kt[2], kt[3]),
                        "value": kt[1],
                    },
                    "value": vexpr,
                })
            else:
                vexpr, _ = self.parse_expr(0)
                items.append({
                    "type": "AstExprTableItem",
                    "kind": "item",
                    "value": vexpr,
                })
            if self.match(",") is None and self.match(";") is None:
                break
        rb = self.eat("}")
        return {
            "type": "AstExprTable",
            "location": self.loc(lb[2], rb[3]),
            "items": items,
        }, rb[3]


_FILE_AST_CACHE = {}


def parse_bytes(data):
    if isinstance(data, str):
        data = data.encode("utf-8", "surrogateescape")
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 100000))
    return Parser(data).parse_root()


def parse_file(path):
    apath = os.path.abspath(path)
    try:
        st = os.stat(apath)
        sig = (st.st_mtime_ns, st.st_size)
    except OSError:
        sig = None
    if sig is not None:
        cached = _FILE_AST_CACHE.get(apath)
        if cached is not None and cached[0] == sig:
            return cached[1]
    with open(apath, "rb") as f:
        data = f.read()
    tree = parse_bytes(data)
    if sig is not None:
        if len(_FILE_AST_CACHE) > 8:
            _FILE_AST_CACHE.clear()
        _FILE_AST_CACHE[apath] = (sig, tree)
    return tree


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(1)
    try:
        parse_file(sys.argv[1])
    except Exception as exc:
        sys.stderr.write("Parse error: %s\n" % exc)
        sys.exit(1)
