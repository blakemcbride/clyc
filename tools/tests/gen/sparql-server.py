# sparql-server.py NTFILE PORT [HTTPSPORT CERT KEY]: a SPARQL endpoint for
# sksidb-test.sh, on 127.0.0.1 only. The triples of NTFILE are held by rdflib,
# which answers the queries; this file is only the HTTP around it.
#   POST /sparql    the answer with a Content-Length
#   POST /chunked   the same answer in chunks
#   POST /auth      only with the user clyc and the password secret-sp
#   POST /error     always 500
#   POST /redirect  302 to /sparql (a client must not follow it with a POST)
#   GET /people.csv, /people.nt, /chunked.csv, /auth/people.csv, /redirect.csv, /bad.csv
#                   files for the web-source checks, from NTFILE's directory
# Every query received is appended to NTFILE.log.
import sys, base64, ssl, threading, urllib.parse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import rdflib
g = rdflib.Graph(); g.parse(sys.argv[1], format='nt')
LOG = sys.argv[1] + '.log'
class H(BaseHTTPRequestHandler):
    protocol_version = 'HTTP/1.1'
    def log_message(self, *a): pass
    def do_POST(self):
        body = self.rfile.read(int(self.headers.get('Content-Length', '0'))).decode('utf-8')
        q = urllib.parse.parse_qs(body).get('query', [''])[0]
        open(LOG, 'a', encoding='utf-8').write(self.path + '\t' + q.replace('\n', ' ') + '\n')
        if self.path == '/error': return self.reply(500, b'it broke', 'text/plain')
        if self.path == '/redirect':
            self.send_response(302); self.send_header('Location', '/sparql'); self.send_header('Content-Length', '0'); self.end_headers(); return
        if self.path == '/auth' and self.headers.get('Authorization') != 'Basic ' + base64.b64encode(b'clyc:secret-sp').decode():
            return self.reply(401, b'who are you', 'text/plain')
        try: out = g.query(q).serialize(format='json')
        except Exception as e: return self.reply(400, str(e).encode('utf-8')[:300], 'text/plain')
        if self.path == '/chunked':
            self.send_response(200); self.send_header('Content-Type', 'application/sparql-results+json')
            self.send_header('Transfer-Encoding', 'chunked'); self.end_headers()
            for i in range(0, len(out), 700):
                piece = out[i:i + 700]; self.wfile.write(b'%x;ext=1\r\n' % len(piece) + piece + b'\r\n')
            self.wfile.write(b'0\r\nX-Trailer: 1\r\n\r\n'); return
        self.reply(200, out, 'application/sparql-results+json')
    def do_GET(self):
        # files for the web-source checks, from the directory of NTFILE
        import os
        open(LOG, 'a', encoding='utf-8').write('GET ' + self.path + '\n')
        d = os.path.dirname(sys.argv[1]); path = self.path.split('?')[0]
        if path == '/redirect.csv':
            self.send_response(302); self.send_header('Location', '/people.csv'); self.send_header('Content-Length', '0'); self.end_headers(); return
        if path.startswith('/auth/'):
            if self.headers.get('Authorization') != 'Basic ' + base64.b64encode(b'clyc:secret-sp').decode():
                return self.reply(401, b'who are you', 'text/plain')
            path = path[5:]
        if path not in ('/people.csv', '/people.nt', '/bad.csv', '/chunked.csv'): return self.reply(404, b'not here', 'text/plain')
        if path == '/bad.csv': return self.reply(200, b'a,b\n1,2,3\n', 'text/csv')
        data = open(os.path.join(d, 'people.csv' if path == '/chunked.csv' else path[1:]), 'rb').read()
        if path == '/chunked.csv':
            self.send_response(200); self.send_header('Content-Type', 'text/csv'); self.send_header('Transfer-Encoding', 'chunked'); self.end_headers()
            for i in range(0, len(data), 500):
                piece = data[i:i + 500]; self.wfile.write(b'%x\r\n' % len(piece) + piece + b'\r\n')
            self.wfile.write(b'0\r\n\r\n'); return
        self.reply(200, data, 'text/csv' if path.endswith('.csv') else 'application/n-triples')
    def reply(self, code, data, kind):
        self.send_response(code); self.send_header('Content-Type', kind); self.send_header('Content-Length', str(len(data))); self.end_headers(); self.wfile.write(data)
servers = [ThreadingHTTPServer(('127.0.0.1', int(sys.argv[2])), H)]
if len(sys.argv) > 5:
    s = ThreadingHTTPServer(('127.0.0.1', int(sys.argv[3])), H)
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); ctx.load_cert_chain(sys.argv[4], sys.argv[5])
    s.socket = ctx.wrap_socket(s.socket, server_side=True); servers.append(s)
for s in servers[1:]: threading.Thread(target=s.serve_forever, daemon=True).start()
print('ready', flush=True)
servers[0].serve_forever()
