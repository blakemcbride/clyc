"""A small client for Clyc's text API (tools/clyc.sh --api).

    from clyc_client import Clyc
    with Clyc() as clyc:
        for planet in clyc.ask("?X", "(#$isa ?X #$GasGiant)"):
            print(planet)

One request is one line of SubL; one line comes back, "200 VALUE" or
"500 MESSAGE". The server runs whatever it is sent: never put text from an
untrusted source into a request.
"""

import re
import socket


class ClycError(Exception):
    """Clyc answered 500."""


class Clyc:
    def __init__(self, host="127.0.0.1", port=3601, timeout=60):
        self.sock = socket.create_connection((host, port), timeout=timeout)
        self.file = self.sock.makefile("rw", encoding="utf-8", newline="\n")

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.file.close()
        self.sock.close()

    def send(self, form):
        """Send one form; return the printed result as text."""
        self.file.write(" ".join(form.splitlines()) + "\n")
        self.file.flush()
        code, _, result = self.file.readline().rstrip("\r\n").partition(" ")
        if code != "200":
            raise ClycError(result)
        return result

    def ask(self, template, sentence, mt="#$EverythingPSC", depth=0):
        """The answers to a query, each in the shape of TEMPLATE."""
        return parse(self.send(
            f"(new-cyc-query '{sentence} {mt} '(:return (:template {template})"
            f" :max-transformation-depth {depth}"
            " :removal-backtracking-productivity-limit 1000))"))

    def tell(self, sentence, mt):
        """Assert a sentence; True if the KB took it."""
        return self.send(f"(cyc-assert '{sentence} {mt})") != "NIL"


def parse(text):
    """Turn a printed list into Python: lists, strings, numbers, names."""
    stack = [[]]
    for tok in re.findall(r'"(?:\\.|[^"\\])*"|#<|[()>]|[^\s()">]+', text):
        if tok == "(":
            stack.append([])
        elif tok == ")":
            done = stack.pop()
            stack[-1].append(done)
        elif tok in ("#<", ">"):        # a function term prints as #<(...)>
            continue
        elif tok[0] == '"':
            stack[-1].append(re.sub(r"\\(.)", r"\1", tok[1:-1]))
        elif re.fullmatch(r"-?\d+", tok):
            stack[-1].append(int(tok))
        else:
            stack[-1].append([] if tok == "NIL" else tok)
    return stack[0][0]


if __name__ == "__main__":
    with Clyc() as clyc:
        for planet in clyc.ask("?X", "(#$isa ?X #$GasGiant)"):
            print(planet)
