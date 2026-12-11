import Models.Discv5ShellNowARM64SystemImages

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded enterInstructions leaveInstructions)

private abbrev g : BitVec 5 → Reg := .gpr

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7,
   0xaa0003f3, 0xf9400260, 0xb100041f, 0x54000080, 0x940010fb,
   0x92800009, 0xf9000269, 0xd2800000, 0xa94363f7, 0xa9425bf5,
   0xa94153f3, 0xa8c47bfd, 0xd65f03c0]

def stubWords : List (BitVec 32) := [0xb0000050, 0xf9401a10, 0xd61f0200]

def helperWords : List (BitVec 32) := [0x18000050, 0x17ffffe7]

def bindIndex : BitVec 32 := 0x62

def commonWords : List (BitVec 32) :=
  [0xb0000051, 0x91044231, 0xa9bf47f0, 0xb0000030, 0xf9401610, 0xd61f0200]

def callDelta : Address := 0x43ec

def stubPC (base : Address) : Address := base + 36 + callDelta

def helperPC (base : Address) : Address := stubPC base + 0x1b0

def commonPC (base : Address) : Address := helperPC base - 0x60

def imagePage (pc : Address) : Address := pc &&& 0xfffffffffffff000

def lazySlot (base : Address) : Address := imagePage (stubPC base) + 0x9030

def loaderCookie (base : Address) : Address := imagePage (commonPC base) + 0x9110

def binderSlot (base : Address) : Address := imagePage (commonPC base + 12) + 0x5028

def instructions : List Instr :=
  enterInstructions ++
    [.logicalShift .W64 .ORR (g 19) .xzr .x0 .LSL 0,
     .ldr .W64 .X64 false .x0 (.Offset (g 19) 0),
     .addSubImm .W64 .ADDS .xzr .x0 1 false,
     .bCond .EQ 16, .bl callDelta,
     .moveWide .W64 .MOVN (g 9) 0 0,
     .str .X64 (g 9) (.Offset (g 19) 0),
     .moveWide .W64 .MOVZ .x0 0 0] ++ leaveInstructions

def stubInstructions : List Instr :=
  [.adr true (g 16) 0x9000, .ldr .W64 .X64 false (g 16) (.Offset (g 16) 0x30), .br (g 16)]

def helperInstructions : List Instr :=
  [.ldrLit .W32 false (g 16) 8, .b (-0x64)]

def commonInstructions : List Instr :=
  [.adr true (g 17) 0x9000, .addSubImm .W64 .ADD (g 17) (g 17) 0x110 false,
   .stp .W64 (g 16) (g 17) (.PreIndex .sp (-16)),
   .adr true (g 16) 0x5000, .ldr .W64 .X64 false (g 16) (.Offset (g 16) 0x28),
   .br (g 16)]

def image : List UInt8 := arm64Image (words ++ stubWords ++ helperWords ++ [bindIndex] ++ commonWords)

theorem decoded : words.map decode = instructions.map some := by decide +kernel

theorem stub_decoded : stubWords.map decode = stubInstructions.map some := by decide +kernel

theorem helper_decoded : helperWords.map decode = helperInstructions.map some := by decide +kernel

theorem common_decoded : commonWords.map decode = commonInstructions.map some := by decide +kernel

end Discv5.ShellClose.ARM64.MacOS
