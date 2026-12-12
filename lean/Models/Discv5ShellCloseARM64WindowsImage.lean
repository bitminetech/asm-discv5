import Models.Discv5ShellNowARM64SystemImages

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (enterInstructions leaveInstructions)

private abbrev g : BitVec 5 → Reg := .gpr

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7,
   0xaa0003f3, 0xf9400a69, 0xf100053f, 0x54000268, 0xf9400260,
   0xb100041f, 0x540000a0, 0x94000298, 0x35000120, 0x92800009,
   0xf9000269, 0xf9400a69, 0xb4000149, 0x9400029e, 0x350000c0,
   0xf9000a7f, 0x14000006, 0xd2800049, 0xf9000a69, 0x14000003,
   0xd2800069, 0xf9000a69, 0xd2800000, 0xa94363f7, 0xa9425bf5,
   0xa94153f3, 0xa8c47bfd, 0xd65f03c0]

def closeThunk : List (BitVec 32) := [0xb0000010, 0xf945ca10, 0xd61f0200]
def cleanupThunk : List (BitVec 32) := [0xb0000010, 0xf945b610, 0xd61f0200]

def closeBranch : Address := 0xa60
def cleanupBranch : Address := 0xa78

def closePC (base : Address) : Address := base + 48 + closeBranch
def cleanupPC (base : Address) : Address := base + 72 + cleanupBranch

def iatSlot (pc : Address) (offset : Address) : Address :=
  (pc &&& 0xfffffffffffff000) + 0x1000 + offset

def closeSlot (base : Address) : Address := iatSlot (closePC base) 0xb90
def cleanupSlot (base : Address) : Address := iatSlot (cleanupPC base) 0xb68

def instructions : List Instr := words.filterMap decode

def thunkInstructions (offset : Address) : List Instr :=
  [.adr true (g 16) 0x1000, .ldr .W64 .X64 false (g 16) (.Offset (g 16) offset), .br (g 16)]

def image : List UInt8 := arm64Image (words ++ closeThunk ++ cleanupThunk)

theorem all_decode : words.map decode = instructions.map some := by decide +kernel
theorem close_thunk_decode : closeThunk.map decode = (thunkInstructions 0xb90).map some :=
  by decide +kernel
theorem cleanup_thunk_decode : cleanupThunk.map decode = (thunkInstructions 0xb68).map some :=
  by decide +kernel

end Discv5.ShellClose.ARM64.Windows
