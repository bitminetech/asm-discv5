import Arm64.Trusted.ISA.Semantics

namespace Discv5.IDVerify.ARM64

open Arm64

/-- The resolved verifier branch depends on the executable link layout. The four
copy branches, digest branch and domain address keep the same displacements. -/
inductive LinkLayout
  | unixRunner
  | linuxNode
  | macosNode
  | windows
  deriving DecidableEq

def verifyBranch : LinkLayout → BitVec 32
  | .unixRunner => 0x94001900
  | .linuxNode => 0x94001a60
  | .macosNode => 0x94001afc
  | .windows => 0x97fff4bc

def verifyOffset : LinkLayout → BitVec 64
  | .unixRunner => 0x6490
  | .linuxNode => 0x6a10
  | .macosNode => 0x6c80
  | .windows => -0x2c80

def words (layout : LinkLayout) : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0xd10303ff, 0xaa0003f3, 0xaa0103f5, 0xaa0203f4, 0x91028056,
   0xaa0303f7, 0xaa0403f8, 0x910003e0, 0x10ffeb61, 0xd2800362, 0x97fffb23,
   0xaa1503e1, 0xd28007e2, 0x97fffb20, 0xaa1603e1, 0xd2800422, 0x97fffb1d,
   0xaa1703e1, 0xd2800402, 0x97fffb1a, 0x910003e0, 0xd2801361, 0x910283e2,
   0xd2800003, 0x97fffba5, 0xaa1303e0, 0x910283e1, 0x91018282, 0xaa1803e3,
   verifyBranch layout, 0xb4000040, 0xd2800040, 0x910303ff, 0xa94573fb, 0xa9446bf9,
   0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def program (base : BitVec 64) (layout : LinkLayout) : Program :=
  Program.ofWords base (words layout) [] noSyscalls

def copyAddress (base : BitVec 64) : BitVec 64 := base - 0x1330
def hashAddress (base : BitVec 64) : BitVec 64 := base - 0x10f0
def domainAddress (base : BitVec 64) : BitVec 64 := base - 0x258
def verifyAddress (base : BitVec 64) (layout : LinkLayout) : BitVec 64 := base + verifyOffset layout

theorem linked_words (layout : LinkLayout) :
    decode ((words layout)[15]!) = some (.adr false .x1 (-0x294)) ∧
    decode ((words layout)[17]!) = some (.bl (-0x1374)) ∧
    decode ((words layout)[20]!) = some (.bl (-0x1380)) ∧
    decode ((words layout)[23]!) = some (.bl (-0x138c)) ∧
    decode ((words layout)[26]!) = some (.bl (-0x1398)) ∧
    decode ((words layout)[31]!) = some (.bl (-0x116c)) ∧
    decode ((words layout)[36]!) = some (.bl (verifyOffset layout - 0x90)) ∧
    decode ((words layout)[37]!) = some (.cbz .W64 false .x0 8) ∧
    decode ((words layout)[46]!) = some (.ret .lr) := by
  cases layout <;> decide +kernel

end Discv5.IDVerify.ARM64
