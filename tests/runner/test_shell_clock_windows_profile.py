"""Closed Windows BCrypt clock profiles and receipt binding regression checks."""
import hashlib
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
tables = load("tick_tables")

class WindowsClockProfileTest(unittest.TestCase):
    def claim(self, isa):
        arm = isa == "arm64"
        return {"function": "discv5_shell_clock", "isa": isa, "os": "windows",
                "profile": check.SHELL_WINDOWS_ARM64_RNG if arm else check.SHELL_WINDOWS_X86_RNG,
                "environment": dict(check.WINDOWS_ARM64_RNG if arm else check.WINDOWS_X86_RNG),
                "localCalls": [{"offset": 28 if arm else 22, "function": "discv5_shell_now"}]}

    def test_named_profiles_reject_wrong_library_abi_and_target(self):
        for isa in ("arm64", "x86_64"):
            claim = self.claim(isa)
            self.assertEqual(check.system_rng_import(claim)["symbol"], "BCryptGenRandom")
            for field, value in (("library", "other.dll"), ("apiAbi", "other"), ("flags", 0)):
                with self.subTest(isa=isa, field=field), self.assertRaises(ValueError):
                    check.environment_boundary({**claim, "environment": {**claim["environment"], field: value}})
            with self.assertRaises(ValueError):
                check.environment_boundary({**claim, "function": "discv5_shell_now"})
            with self.assertRaises(ValueError):
                check.shell_calls({**claim, "localCalls": [{"offset": 1, "function": "discv5_shell_now"}]})
            with self.assertRaises(ValueError):
                check.shell_calls({**claim, "localCalls": claim["localCalls"] + [{"offset": 4, "function": "other"}]})

    def test_arm64_rejects_additional_or_indirect_transfer(self):
        call = (0x94000000).to_bytes(4, "little")
        with self.assertRaises(ValueError):
            images.arm64_calls(call * 3, [{"offset": 0}, {"offset": 4}])
        with self.assertRaises(ValueError):
            images.arm64_calls(call + (0xd63f0200).to_bytes(4, "little"), [{"offset": 0}])

    def test_iat_requires_exact_library_and_symbol(self):
        headers = "ImageBase 0000000140000000\n"
        imports = ("Import {\n  Name: bcrypt.dll\n  ImportAddressTableRVA: 0x1000\n"
                   "  Symbol: BCryptGenRandom (0)\n}\n"
                   "Import {\n  Name: KERNEL32.dll\n  ImportAddressTableRVA: 0x1010\n"
                   "  Symbol: GetTickCount64 (0)\n}\n")
        with patch.object(images.subprocess, "check_output", side_effect=[headers, imports]):
            images.windows_clock_slot("node", "bcrypt.dll", "BCryptGenRandom", 0x140001000)
        with patch.object(images.subprocess, "check_output", side_effect=[headers, imports]):
            with self.assertRaises(ValueError):
                images.windows_clock_slot("node", "KERNEL32.dll", "GetTickCount64", 0x140001000)
        with patch.object(images.subprocess, "check_output", side_effect=[headers, imports]):
            with self.assertRaises(ValueError):
                images.windows_clock_slot("node", "bcrypt.dll", "GetTickCount64", 0x140001000)

    def test_receipt_rejects_swapped_bindings_and_wrong_thunk(self):
        claim = self.claim("x86_64")
        binding = check.system_rng_import(claim)
        call_pc, stub, slot = 0x1035, 0x1100, 0x1200
        call = b"\xe8" + (stub-call_pc-5).to_bytes(4,"little",signed=True)
        thunk = b"\xff\x25" + (slot-stub-6).to_bytes(4,"little",signed=True)
        digest = "a" * 64
        entry = {"instruction": hex(call_pc), "stub": hex(stub), "slot": hex(slot),
                 "library": "bcrypt.dll", "symbol": "BCryptGenRandom", "apiAbi": "win64",
                 "artifactSha256": digest, "stubSha256": hashlib.sha256(thunk).hexdigest(),
                 "callEncoding": call.hex(), "stubEncoding": thunk.hex()}
        record = {"archive": {"address": "0x200", "rngImportRelocation": {
                     "instruction": "0x235", "relocation": "0x236",
                     "type": "IMAGE_REL_AMD64_REL32", "symbol": "BCryptGenRandom"}},
                  "node": {"address": "0x1000", "sha256": digest, "rngImport": entry}}
        kinds = {"archive", "node"}
        tables.validate_rng_evidence(claim, record, kinds, binding)
        for field, bad in (("library", "KERNEL32.dll"), ("symbol", "GetTickCount64"),
                           ("apiAbi", "other"), ("slot", "0x1208"), ("stub", "0x1108"),
                           ("artifactSha256", "b" * 64), ("callEncoding", "e800000000")):
            with self.subTest(field=field), self.assertRaises(ValueError):
                changed = {**record, "node": {**record["node"], "rngImport": {**entry, field: bad}}}
                tables.validate_rng_evidence(claim, changed, kinds, binding)
        changed = {**record, "archive": {**record["archive"], "rngImportRelocation": {
            **record["archive"]["rngImportRelocation"], "symbol": "GetTickCount64"}}}
        with self.assertRaises(ValueError):
            tables.validate_rng_evidence(claim, changed, kinds, binding)

if __name__ == "__main__":
    unittest.main()
