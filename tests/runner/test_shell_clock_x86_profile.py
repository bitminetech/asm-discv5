"""Regression checks for the Linux x86-64 clock entropy verifier profile."""
import importlib.util
from pathlib import Path
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent

def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

check = load("check_equal")
images = load("check_equal_images")
helpers = load("check_byte_helper_images")

class ClockProfileTest(unittest.TestCase):
    def test_profile_rejects_other_targets_and_calls(self):
        claim = {"function": "discv5_shell_clock", "isa": "x86_64", "os": "linux",
                 "profile": check.SHELL_X86_CLOCK_ENTROPY, "environment": check.LINUX_X86_ENTROPY,
                 "localCalls": [{"offset": 22, "function": "discv5_shell_now"}]}
        self.assertEqual(check.environment_boundary(claim), check.LINUX_X86_ENTROPY)
        self.assertEqual(check.shell_calls(claim), claim["localCalls"])
        with self.assertRaises(ValueError):
            check.environment_boundary({**claim, "isa": "arm64"})
        with self.assertRaises(ValueError):
            check.shell_calls({**claim, "localCalls": [{"offset": 23, "function": "discv5_shell_now"}]})

    def test_encoded_call_and_syscall(self):
        body = b"\xe8\xfb\xff\xff\xff\x0f\x05"
        self.assertEqual(images.x86_calls(body, [{"offset": 0}], 5), {0: 0})
        with self.assertRaises(ValueError):
            images.x86_calls(body, [{"offset": 1}], 5)
        with self.assertRaises(ValueError):
            images.x86_calls(body, [{"offset": 0}], 4)

    def test_linked_disassembly_rejects_extra_system_transfer(self):
        body = b"\xe8\xfb\xff\xff\xff\x0f\x05\x0f\x05"
        listing = "   100: e8 fb ff ff ff  callq 0x100\n   105: 0f 05  syscall\n   107: 0f 05  syscall\n"
        with patch.object(helpers.subprocess, "check_output", return_value=listing):
            with self.assertRaises(ValueError):
                helpers.check_x86_calls("node", 0x100, body, {0: "child"}, syscall=5)

    def test_linked_disassembly_rejects_extra_calls_and_bad_coverage(self):
        cases = [
            (b"\xe8\xfb\xff\xff\xff\x0f\x05\xe8\xf4\xff\xff\xff",
             "   100: e8 fb ff ff ff  callq 0x100\n   105: 0f 05  syscall\n   107: e8 f4 ff ff ff  callq 0x100\n"),
            (b"\xe8\xfb\xff\xff\xff\x0f\x05\xff\xd0",
             "   100: e8 fb ff ff ff  callq 0x100\n   105: 0f 05  syscall\n   107: ff d0  callq *%rax\n"),
            (b"\xe8\xfb\xff\xff\xff\x0f\x05\x90",
             "   100: e8 fb ff ff ff  callq 0x100\n   105: 0f 05  syscall\n   107: cc  int3\n"),
        ]
        for body, listing in cases:
            with self.subTest(body=body), patch.object(helpers.subprocess, "check_output", return_value=listing):
                with self.assertRaises(ValueError):
                    helpers.check_x86_calls("node", 0x100, body, {0: "child"}, syscall=5)

if __name__ == "__main__":
    unittest.main()
