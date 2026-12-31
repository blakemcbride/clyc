# The knowledge base

The OpenCyc 4.0 knowledge base (2012; 188,111 constants, 48,238 function
terms, 1,889,842 assertions), as the binary dump the OpenCyc 4.0 release
ships in `server/cyc/run/units/5022/`: all 65 files, unchanged, 607 MB.

They are kept here as three `xz` archives of about 31 MB each
(`opencyc-4.0-kb-1.tar.xz` to `-3`; a file on GitHub may not pass 100 MB).
`tools/kb-dir.sh` unpacks them into `kb/units/5022/` the first time Clyc is
built or started, and every tool takes the KB from there. Set `CLYC_KB` to
load a dump from somewhere else. The unpacked directory is not tracked.

Clyc reads the `.cfasl` files. The tables of the English parser
(`nl-trie-*`) and `lexicon-cache.cfasl` are part of the release and are
included, but nothing here reads them yet.

## Licence

Copyright (c) 1995-2012 Cycorp, Inc. The OpenCyc Knowledge Base is licensed
under the Apache License, Version 2.0. `LEGAL.txt` is the release's own
licence file, unchanged; it holds the full text and the terms for the other
parts of the release.
