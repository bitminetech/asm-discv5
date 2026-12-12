import Models.Discv5ShellNowARM64SystemImages

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline

def words : List (BitVec 32) :=
  [0xa9b47bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xaa0003f3,
   0xaa0103f4, 0xaa0203f5, 0xd2800309, 0xf90002a9, 0xd28000e9, 0xf90006a9,
   0xf9000abf, 0xd28002c9, 0xf940068a, 0xf100055f, 0x54000241, 0x91004280,
   0xf9400661, 0x910103e2, 0x97ffff20, 0xd28005e9, 0xb4000180, 0xaa0003e5,
   0xf9400260, 0x9100e281, 0xf9401a82, 0x52800003, 0x910103e4, 0x9400010c,
   0xb6f800a0, 0x9400010d, 0xb9400000, 0x2a0003e9, 0xf9000aa9, 0xd2800000,
   0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8cc7bfd, 0xd65f03c0]

private abbrev g : BitVec 5 → Reg := .gpr

def instructions : List Instr :=
  [.stp .W64 (g 29) .lr (.PreIndex .sp (-192)),
   .addSubImm .W64 .ADD (g 29) .sp 0 false,
   .stp .W64 (g 19) (g 20) (.Offset .sp 16),
   .stp .W64 (g 21) (g 22) (.Offset .sp 32),
   .stp .W64 (g 23) (g 24) (.Offset .sp 48),
   .logicalShift .W64 .ORR (g 19) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (g 20) .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR (g 21) .xzr .x2 .LSL 0,
   .moveWide .W64 .MOVZ (g 9) 24 0,
   .str .X64 (g 9) (.Offset (g 21) 0),
   .moveWide .W64 .MOVZ (g 9) 7 0,
   .str .X64 (g 9) (.Offset (g 21) 8),
   .str .X64 .xzr (.Offset (g 21) 16),
   .moveWide .W64 .MOVZ (g 9) 22 0,
   .ldr .W64 .X64 false (g 10) (.Offset (g 20) 8),
   .addSubImm .W64 .SUBS .xzr (g 10) 1 false,
   .bCond .NE 72,
   .addSubImm .W64 .ADD .x0 (g 20) 16 false,
   .ldr .W64 .X64 false .x1 (.Offset (g 19) 8),
   .addSubImm .W64 .ADD .x2 .sp 64 false,
   .bl (-896),
   .moveWide .W64 .MOVZ (g 9) 47 0,
   .cbz .W64 false .x0 48,
   .logicalShift .W64 .ORR (g 5) .xzr .x0 .LSL 0,
   .ldr .W64 .X64 false .x0 (.Offset (g 19) 0),
   .addSubImm .W64 .ADD .x1 (g 20) 56 false,
   .ldr .W64 .X64 false .x2 (.Offset (g 20) 48),
   .moveWide .W32 .MOVZ (g 3) 0 0,
   .addSubImm .W64 .ADD (g 4) .sp 64 false,
   .bl 0x430,
   .tbz .W64 false .x0 63 20,
   .bl 0x434,
   .ldr .W32 .W32 false .x0 (.Offset .x0 0),
   .logicalShift .W32 .ORR (g 9) .xzr .x0 .LSL 0,
   .str .X64 (g 9) (.Offset (g 21) 16),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (g 23) (g 24) (.Offset .sp 48),
   .ldp .W64 false (g 21) (g 22) (.Offset .sp 32),
   .ldp .W64 false (g 19) (g 20) (.Offset .sp 16),
   .ldp .W64 false (g 29) .lr (.PostIndex .sp 192),
   .ret .lr]

theorem decoded : words.map decode = instructions.map some := by decide +kernel

inductive Import where
  | sendto | errno
  deriving DecidableEq

def stubWords : Import → List (BitVec 32)
  | .sendto => [0xd0000050, 0xf9401a10, 0xd61f0200]
  | .errno => [0xd0000050, 0xf9400210, 0xd61f0200]

def stubPC (base : Address) : Import → Address
  | .sendto => base + 0x4a4
  | .errno => base + 0x4b0

def page (pc : Address) : Address := pc &&& 0xfffffffffffff000

def slotOffset : Import → Address
  | .sendto => 0x30
  | .errno => 0

def gotSlot (base : Address) (name : Import) : Address :=
  page (stubPC base name) + 0xa000 + slotOffset name

def stubInstructions (name : Import) : List Instr :=
  [.adr true (g 16) 0xa000, .ldr .W64 .X64 false (g 16) (.Offset (g 16) (slotOffset name)), .br (g 16)]

def image : List UInt8 := Discv5.Baseline.arm64Image (words ++ stubWords .sendto ++ stubWords .errno)

theorem stubDecoded (name : Import) : (stubWords name).map decode = (stubInstructions name).map some := by
  cases name <;> decide +kernel

end Discv5.ShellSend.ARM64.MacOS
