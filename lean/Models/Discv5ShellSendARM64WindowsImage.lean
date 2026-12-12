import Models.Discv5ShellNowARM64SystemImages

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xd10203ff,
   0xaa0003f3, 0xaa0103f4, 0xaa0203f5, 0xd2800309, 0xf90002a9, 0xd28000e9,
   0xf90006a9, 0xf9000abf, 0xd284e4d7, 0xf940068a, 0xf100055f, 0x54000241,
   0x91004280, 0xf9400661, 0x910003e2, 0x97fffeff, 0xd284e7f7, 0xb4000180,
   0x2a0003e5, 0xf9400260, 0x9100e281, 0xf9401a82, 0x52800003, 0x910003e4,
   0x9400030b, 0x3100041f, 0x54000081, 0x940002ff, 0x2a0003f7, 0xf9000ab7,
   0xd2800000, 0x910203ff, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c47bfd,
   0xd65f03c0]

def sendWords : List (BitVec 32) :=
  [0xb0000010, 0xf945de10, 0xd61f0200]

def errorWords : List (BitVec 32) :=
  [0xb0000010, 0xf945be10, 0xd61f0200]

def image : List UInt8 :=
  (words ++ sendWords ++ errorWords).flatMap fun w =>
    (List.range 4).map fun n => UInt8.ofNat (w.toNat / 256 ^ n % 256)

private abbrev g : BitVec 5 → Reg := .gpr

def instructions : List Instr :=
  [.stp .W64 (g 29) .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD (g 29) .sp 0 false,
   .stp .W64 (g 19) (g 20) (.Offset .sp 16),
   .stp .W64 (g 21) (g 22) (.Offset .sp 32),
   .stp .W64 (g 23) (g 24) (.Offset .sp 48),
   .addSubImm .W64 .SUB .sp .sp 128 false,
   .logicalShift .W64 .ORR (g 19) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (g 20) .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR (g 21) .xzr .x2 .LSL 0,
   .moveWide .W64 .MOVZ (g 9) 24 0,
   .str .X64 (g 9) (.Offset (g 21) 0),
   .moveWide .W64 .MOVZ (g 9) 7 0,
   .str .X64 (g 9) (.Offset (g 21) 8),
   .str .X64 .xzr (.Offset (g 21) 16),
   .moveWide .W64 .MOVZ (g 23) 10022 0,
   .ldr .W64 .X64 false (g 10) (.Offset (g 20) 8),
   .addSubImm .W64 .SUBS .xzr (g 10) 1 false,
   .bCond .NE 72,
   .addSubImm .W64 .ADD .x0 (g 20) 16 false,
   .ldr .W64 .X64 false .x1 (.Offset (g 19) 8),
   .addSubImm .W64 .ADD .x2 .sp 0 false,
   .bl (-1028),
   .moveWide .W64 .MOVZ (g 23) 10047 0,
   .cbz .W64 false .x0 48,
   .logicalShift .W32 .ORR (g 5) .xzr .x0 .LSL 0,
   .ldr .W64 .X64 false .x0 (.Offset (g 19) 0),
   .addSubImm .W64 .ADD .x1 (g 20) 56 false,
   .ldr .W64 .X64 false .x2 (.Offset (g 20) 48),
   .moveWide .W32 .MOVZ (g 3) 0 0,
   .addSubImm .W64 .ADD (g 4) .sp 0 false,
   .bl 3116,
   .addSubImm .W32 .ADDS .xzr .x0 1 false,
   .bCond .NE 16,
   .bl 3068,
   .logicalShift .W32 .ORR (g 23) .xzr .x0 .LSL 0,
   .str .X64 (g 23) (.Offset (g 21) 16),
   .moveWide .W64 .MOVZ .x0 0 0,
   .addSubImm .W64 .ADD .sp .sp 128 false,
   .ldp .W64 false (g 23) (g 24) (.Offset .sp 48),
   .ldp .W64 false (g 21) (g 22) (.Offset .sp 32),
   .ldp .W64 false (g 19) (g 20) (.Offset .sp 16),
   .ldp .W64 false (g 29) .lr (.PostIndex .sp 64),
   .ret .lr]

def importInstructions (offset : BitVec 64) : List Instr :=
  [.adr true (g 16) 0x1000, .ldr .W64 .X64 false (g 16) (.Offset (g 16) offset), .br (g 16)]

theorem image_decode : words.map decode = instructions.map some := by decide +kernel
theorem send_decode : sendWords.map decode = (importInstructions 0xbb8).map some := by decide +kernel
theorem error_decode : errorWords.map decode = (importInstructions 0xb78).map some := by decide +kernel

end Discv5.ShellSend.ARM64.Windows
