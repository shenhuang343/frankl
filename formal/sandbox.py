#!/usr/bin/env python3
"""Provide an empty parent for the sandbox's /run/user mount on minimal Linux hosts."""
import os
import sys

args = sys.argv[1:]
if "/run/user" in args:
    idx = args.index("/run/user") - 1
    if idx < 0 or args[idx] != "--tmpfs":
        raise SystemExit("Unexpected bubblewrap mount arguments")
    args[idx:idx] = ["--tmpfs", "/run"]
os.execv("/usr/bin/bwrap", ["/usr/bin/bwrap", *args])
