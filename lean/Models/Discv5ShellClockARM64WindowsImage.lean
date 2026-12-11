import Models.Discv5ShellNowARM64SystemImages

namespace Discv5.ShellClock.ARM64.Windows
open Arm64 Discv5.Baseline

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7,
   0xaa0003f3, 0xd2800114, 0x97ffffe5, 0xaa0003e0, 0xf9000260,
   0xd2800000, 0x91002261, 0x52800402, 0x52800043, 0x94000362,
   0x35000040, 0xd2800014, 0xaa1403e0, 0xa94363f7, 0xa9425bf5,
   0xa94153f3, 0xa8c47bfd, 0xd65f03c0]

def importWords : List (BitVec 32) := [0xb0000010, 0xf945ae10, 0xd61f0200]
def image : List UInt8 := arm64Image (words ++ importWords)
private abbrev g : BitVec 5 → Reg := .gpr

def instructions : List Instr :=
  [.stp .W64 (g 29) .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD (g 29) .sp 0 false,
   .stp .W64 (g 19) (g 20) (.Offset .sp 16),
   .stp .W64 (g 21) (g 22) (.Offset .sp 32),
   .stp .W64 (g 23) (g 24) (.Offset .sp 48),
   .logicalShift .W64 .ORR (g 19) .xzr .x0 .LSL 0,
   .moveWide .W64 .MOVZ (g 20) 8 0,
   .bl (-108),
   .logicalShift .W64 .ORR .x0 .xzr .x0 .LSL 0,
   .str .X64 .x0 (.Offset (g 19) 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .addSubImm .W64 .ADD .x1 (g 19) 8 false,
   .moveWide .W32 .MOVZ .x2 32 0,
   .moveWide .W32 .MOVZ .x3 2 0,
   .bl 0xd88,
   .cbz .W32 true .x0 8,
   .moveWide .W64 .MOVZ (g 20) 0 0,
   .logicalShift .W64 .ORR .x0 .xzr (g 20) .LSL 0,
   .ldp .W64 false (g 23) (g 24) (.Offset .sp 48),
   .ldp .W64 false (g 21) (g 22) (.Offset .sp 32),
   .ldp .W64 false (g 19) (g 20) (.Offset .sp 16),
   .ldp .W64 false (g 29) .lr (.PostIndex .sp 64),
   .ret .lr]

def importInstructions : List Instr :=
  [.adr true (g 16) 0x1000, .ldr .W64 .X64 false (g 16) (.Offset (g 16) 0xb58), .br (g 16)]

theorem image_decode : words.map decode = instructions.map some := by decide +kernel
theorem import_decode : importWords.map decode = importInstructions.map some := by decide +kernel
end Discv5.ShellClock.ARM64.Windows
