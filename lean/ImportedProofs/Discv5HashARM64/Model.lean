import ImportedProofs.Discv5HashARM64.KeccakActual

namespace Discv5.Hash.ARM64

open Arm64

structure CallWords where
  copy : BitVec 32
  sha : BitVec 32
  keccak : BitVec 32

def words (calls : CallWords) : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0xd10543ff, 0xaa0203f3, 0xaa0303f4, 0xd2802909, 0xf90003e9,
   0xd2800309, 0xf90007e9, 0xf9000be1, 0xaa0103e2, 0xaa0003e1, 0x910063e0,
   calls.copy, 0x910003e0, 0xaa1303e1, 0xb5000074, calls.sha, 0x14000002,
   calls.keccak, 0x910543ff, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5,
   0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def program (base : Address) (calls : CallWords) : Program :=
  Program.ofWords base (words calls) [] noSyscalls

def savedArea (cpu : State) : Address := cpu.sp - 96#64
def stackInputAddress (cpu : State) : Address := cpu.sp - 432#64
def stackPayloadAddress (cpu : State) : Address := stackInputAddress cpu + 24#64

def dispatch : List Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0 false,
   .logicalShift .W64 .ORR .x1 .xzr .x19 .LSL 0,
   .cbz .W64 true .x20 12#64]

theorem dispatch_decoded (calls : CallWords) :
    ((words calls).drop 19 |>.take 3).map decode = dispatch.map some := by
  exact (show [decode 0x910003e0, decode 0xaa1303e1, decode 0xb5000074] = dispatch.map some
    from by decide +kernel)

theorem ret_decoded (calls : CallWords) :
    decode ((words calls)[32]!) = some (.ret .lr) := by
  exact (show decode 0xd65f03c0 = some (.ret .lr) from by decide +kernel)

end Discv5.Hash.ARM64
