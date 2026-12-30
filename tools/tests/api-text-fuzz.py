#!/usr/bin/env python3
"""api-text-fuzz.py BASEPORT: the text API port under requests that the Lisp
reader finds odd and under harmless requests damaged at random (characters
changed, dropped, doubled, parentheses and quotation marks put in, cut
short). Each goes on a connection of its own, and after each the port must
still answer (+ 1 2). The random choices come from a fixed seed. See
api-text-fuzz-test.sh."""
import os, random, socket, sys

base = int(sys.argv[1])
rng = random.Random(20261230)

def send(text, wait=0.3):
    try:
        s = socket.create_connection(("127.0.0.1", base + 1), timeout=10)
    except OSError:
        return None
    got = b""
    try:
        s.settimeout(wait)
        s.sendall(text if isinstance(text, bytes) else text.encode("utf-8", "replace"))
        try:
            got = s.recv(4096)
        except (socket.timeout, OSError):
            pass
    except OSError:
        pass
    finally:
        try: s.close()
        except OSError: pass
    return got

def alive():
    try:
        s = socket.create_connection(("127.0.0.1", base + 1), timeout=10)
        s.settimeout(60)
        s.sendall(b"(+ 1 2)\n")
        line = s.makefile("rb").readline()
        s.close()
        return line.strip() == b"200 3"
    except OSError:
        return False

# What the reader finds odd. None of these may be evaluated into harm: the
# reader has *READ-EVAL* off, and the forms only build and return data.
ODD = [
    "'#1=(1 . #1#)", "'#1=(#1#)", "'#1=(1 2 #1# 3)", "(list '#1=(a #1#))", "'#1=#(1 #1#)",
    "1e999999999", "1d999999999", "-1e-999999999", "1/0", "(quote 1/0)", "#c(1 2)", "#c(1 0/0)",
    "#b102", "#x", "#36rZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZ", "#99r1", "1.0e", ".", "..", "...",
    "(1 . 2 3)", "( . 1)", "(1 . )", "'(a . b . c)", "#(1 2", "#*1012", "#*", "#0()", "#3(1 2 3 4)",
    "#p\"/no/such/file\"", "#p\"", "#s(nosuchstruct :a 1)", "#s(", "#'car", "#'", "#:foo", "#:", "#+sbcl 1",
    "#-sbcl 1", "#+(or) (+ 1 2)", "#+", "#|unterminated", "#| |# (+ 1 2)", "#|#|nested|#|#(+ 1 2)",
    "|unterminated", "|a b|", "(|+| 1 2)", "\\", "a\\", "\"a\\", "\"\\\"", "#\\", "#\\nosuchcharacter",
    "#\\U+110000", "#\\x", "`(a ,b)", "`(a ,@b)", ",a", ",@a", "`", "'", "''''''''''a", "#.", "#.(+ 1 2)",
    "#.(sb-ext:exit)", "#$", "#$NoSuchConstantZz", "#$Dog#$Cat", "(#$isa)", "#$1", "#$-", "#G\"x\"", "#<foo>",
    "#<", "#", "##", "#1#", "#1=", "#1=#1#", "#1=(a) #1=(b)", "#999999999999999999999=a", "nosuchpackage:foo",
    "nosuchpackage::foo", "cl:nosuchsymbol", ":", "::", ":::", "a:b:c", "sb-ext:", "(cl:+ 1 2)", "(cl-user::foo)",
    "(+ 1 2", "+ 1 2)", ")", "))))))))", "((((((((", "()", "(())", "(nil)", "(t)", "nil", "t", "5", "\"\"",
    "(quote)", "(quote a b)", "(function)", "(function 5)", "(lambda)", "((lambda (x) x) 1)", "(5 5)", "(\"a\" 1)",
    "(nil 1)", "(#$Dog 1)", "((+ 1 2))", "(+ . 1)", "(+ 1 . 2)", "(if)", "(let)", "(let ((x)) x)", "(let (1) 2)",
    "(setq)", "(setq 5 5)", "(progn . 5)", "(block)", "(return-from nosuch 1)", "(go nowhere)", "(catch)",
    "(unwind-protect)", "(multiple-value-call)", "(the)", "(the fixnum \"a\")", "(declare (optimize (safety 0)))",
    "(eval-when)", "(load-time-value)", "(symbol-macrolet)", "(macrolet)", "(flet)", "(labels)", "(tagbody 1 1)",
    "(progv 5 5)", "(locally)", "\x00", "\x01\x02\x03", "\x7f", "\r", "\t\t\t", "    ", "\xff\xfe", "caf\u00e9",
    "\u2028", "(+ 1 2)\x00", "(+ 1\x002)", "(\u00e9 1 2)", "'\u00e9", "(string-upcase \"stra\u00dfe\")",
    "(length \"" + "a" * 70000 + "\")", "(" + "a " * 30000 + ")", "'" + "(" * 300 + ")" * 300,
    "'" + "'" * 5000 + "a", "A" * 100000, "(+ " + "1 " * 50000 + ")", "\"" + "\\\\" * 20000 + "\"",
    ";" + "c" * 1000, "; a comment and nothing else", "(+ 1 ; comment\n 2)", "(+ 1 #| c |# 2)",
]

BASES = [
    "(+ 1 2)",
    "(find-constant \"Dog\")",
    "(constant-name #$Dog)",
    "(length (all-genls #$Dog #$BaseKB))",
    "(new-cyc-query '(#$isa ?X #$Planet) #$UniverseDataMt '(:max-number 3 :max-time 5))",
    "(cyc-evaluate '(#$PlusFn 1 2.5))",
    "(el-wff? '(#$isa (#$JuvenileFn #$Dog) #$Collection))",
    "(list :a 'b \"c\" 1.5d0 -7 #\\a nil t)",
]
PUT = "()'\"#|\\;`,.:$? \n\t\x00"

def damaged(text):
    for _ in range(140):
        kind = rng.randrange(7)
        i = rng.randrange(len(text))
        if kind == 0:
            yield text[:i] + rng.choice(PUT) + text[i + 1:]
        elif kind == 1:
            yield text[:i] + rng.choice(PUT) + text[i:]
        elif kind == 2:
            yield text[:i] + text[i + 1:]
        elif kind == 3:
            yield text[:i] + text[i] * rng.randrange(2, 40) + text[i + 1:]
        elif kind == 4:
            yield text[:i]
        elif kind == 5:
            yield text[:i] + chr(rng.randrange(1, 0x2500)) + text[i + 1:]
        else:
            j = rng.randrange(len(text))
            a, b = min(i, j), max(i, j)
            yield text[:a] + text[b:] + text[a:b]

n = ok = 0
show = os.environ.get("TEXT_FUZZ_SHOW")
recent = []
def one(request):
    global n, ok, recent
    n += 1
    got = send(request + "\n")
    recent = (recent + [request[:60]])[-5:]
    if show:
        print("  %r => %r" % (request[:50], (got or b"")[:60]))
    if b"200 3" == (got or b"").strip() and request.lstrip().startswith("#."):
        print("TEXTFUZZ #. was evaluated: %r" % request[:60])
        return
    if alive():
        ok += 1
    else:
        print("TEXTFUZZ the server did not answer after one of: %r" % recent)
        if not alive():
            print("TEXTFUZZ the server is gone; stopping")
            print("TEXTFUZZ %d of %d" % (ok, n))
            sys.exit(1)

for request in BASES:
    n += 1
    got = send(request + "\n", 30)
    if got and got.startswith(b"200 "):
        ok += 1
    else:
        print("TEXTFUZZ %s whole: reply %r" % (request[:40], (got or b"")[:60]))
for request in ODD:
    one(request)
for request in BASES:
    for bad in damaged(request):
        one(bad)
print("TEXTFUZZ %d of %d" % (ok, n))
