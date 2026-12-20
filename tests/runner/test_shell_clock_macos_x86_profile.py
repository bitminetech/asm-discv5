import copy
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

check, images, tables = map(load, ("check_equal", "check_equal_images", "tick_tables"))

class IntelMacClockTest(unittest.TestCase):
    def fixture(self):
        claim = {"function":"discv5_shell_clock", "isa":"x86_64", "os":"macos",
                 "profile":check.SHELL_MACOS_X86_RNG, "environment":dict(check.MACOS_X86_RNG),
                 "localCalls":[{"offset":22,"function":"discv5_shell_now"}]}
        digest="a"*64
        thunk=bytes.fromhex("ff2571880000")
        archive={"instruction":"0x15c","stub":"0x4d9","symbol":"_getentropy", "callEncoding":"e878030000",
                 "artifactSha256":digest,"relocations":[{"address":"0x4db","type":"X86_64_RELOC_GOT","symbol":"_getentropy"}]}
        node={"instruction":"0x10000642c","stub":"0x1000067a9","slot":"0x10000f020","library":"libSystem",
              "symbol":"_getentropy","apiAbi":"sysv","stubSha256":hashlib.sha256(thunk).hexdigest(),
              "artifactSha256":digest,"stubEncoding":thunk.hex(),"callEncoding":"e878030000"}
        record={"archive":{"address":"0x130","sha256":digest,"rngImportRelocations":archive,
                           "localRelocations":[{"offset":45,"type":"X86_64_RELOC_BRANCH","targetSymbol":".Lshell_clock_entropy"}]},
                "node":{"address":"0x100006400","sha256":digest,"rngImport":node}}
        return claim,record

    def test_errno_got_does_not_overlap_next_function(self):
        helper = load("check_byte_helper_images")
        # The errno thunk ends at 0x2d8, and ShellSend begins at 0x2e0.
        got = (0x2d4, "X86_64_RELOC_GOT", "___error@GOTPCREL")
        for start in (0x2d8, 0x2e0):
            self.assertEqual(helper.relocate_text(bytearray(8), start, "x86_64", "", [got], {}), [])
        for start in (0x2d0, 0x2d4, 0x2d7):
            with self.assertRaisesRegex(ValueError, "X86_64_RELOC_GOT"):
                helper.relocate_text(bytearray(8), start, "x86_64", "", [got], {})

    def test_invalid_metadata_and_extra_calls(self):
        c,_=self.fixture()
        check.shell_calls(c)
        for field,value in [("library","other"),("apiAbi","win64"),("offset",48)]:
            with self.assertRaises(ValueError): check.environment_boundary({**c,"environment":{**c["environment"],field:value}})
        for calls in ([], c["localCalls"]+[{"offset":44,"function":"wrong"}]):
            with self.assertRaises(ValueError): check.shell_calls({**c,"localCalls":calls})
        for encoding in (bytes.fromhex("ff1500000000"),bytes.fromhex("e900000000")):
            with self.assertRaises(ValueError): images.x86_calls(encoding,[{"offset":0}])

    def test_receipt_rejects_mismatches(self):
        c,record=self.fixture(); binding=check.system_rng_import(c)
        tables.validate_rng_evidence(c,record,{"archive","node"},binding)
        cases=[("node","rngImport","library","other"),("node","rngImport","apiAbi","win64"),
               ("node","rngImport","slot","0x10000f018"),("node","rngImport","symbol","_clock_gettime_nsec_np"),
               ("node","rngImport","callEncoding","e800000000"),("archive","rngImportRelocations","stub","0x4d8")]
        for kind,section,key,value in cases:
            r=copy.deepcopy(record);r[kind][section][key]=value
            with self.subTest(key=key),self.assertRaises(ValueError): tables.validate_rng_evidence(c,r,{"archive","node"},binding)
        for field,value in [("type","X86_64_RELOC_BRANCH"),("symbol","_clock_gettime_nsec_np")]:
            r=copy.deepcopy(record);r["archive"]["rngImportRelocations"]["relocations"][0][field]=value
            with self.assertRaises(ValueError): tables.validate_rng_evidence(c,r,{"archive","node"},binding)
        r=copy.deepcopy(record);r["archive"]["localRelocations"][0]["type"]="X86_64_RELOC_GOT"
        with self.assertRaises(ValueError): tables.validate_rng_evidence(c,r,{"archive","node"},binding)

    def test_lazy_and_wrong_binding_rejected(self):
        indirect="Indirect symbols for (__DATA_CONST,__got)\n  0x1000  42  _getentropy\n"
        bind="__DATA_CONST __got 0x1000 pointer 0 libSystem _getentropy\n"
        for library,symbol,lazy in [("other","_getentropy",""),("libSystem","_clock_gettime_nsec_np",""),
                                    ("libSystem","_getentropy","__DATA_CONST __got 0x1000 pointer 0 libSystem _getentropy")]:
            with patch.object(images.subprocess,"check_output",side_effect=[indirect,bind,lazy,""]):
                with self.assertRaises(ValueError): images.macos_clock_slot("node",library,symbol,0x1000)

if __name__ == "__main__": unittest.main()
