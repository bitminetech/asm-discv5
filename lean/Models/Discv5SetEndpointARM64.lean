import Models.Discv5EntrySetARM64
import Models.Discv5StoreBEARM64
import Reference.Discv5SetEndpoint

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline

def words : List (BitVec 32) :=
  [0xa9b97bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb, 0xaa0003f3,
   0xaa0103f4, 0xd2800018, 0xf9400689, 0xf100113f, 0x54000161, 0xaa1303e0, 0x10ff90e1, 0xd2800042,
   0x91004283, 0xd2800084, 0x97ffff4a, 0xaa000318, 0x10ff9055, 0xd2800076, 0x1400000c, 0xf100193f,
   0x54000361, 0xaa1303e0, 0x10ff8fa1, 0xd2800062, 0x91004283, 0xd2800204, 0x97ffff3e, 0xaa000318,
   0x10ff8f15, 0xd2800096, 0xf9400289, 0xb4000209, 0xd280004a, 0xd280002b, 0xf104013f, 0x9a8a3177,
   0x910183e0, 0xaa0903e1, 0xaa1703e2, 0x97fffa71, 0xaa1303e0, 0xaa1503e1, 0xaa1603e2, 0x910183e3,
   0xaa1703e4, 0x97ffff2b, 0xaa000318, 0xaa1803e0, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5,
   0xa94153f3, 0xa8c77bfd, 0xd65f03c0]

private abbrev g : BitVec 5 → Reg := .gpr
private abbrev mov (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0
private abbrev literal (dst : Reg) (value : BitVec 16) : Instr := .moveWide .W64 .MOVZ dst value 0
private abbrev add (dst src : Reg) (n : BitVec 12) : Instr := .addSubImm .W64 .ADD dst src n false
private abbrev cmp (src : Reg) (n : BitVec 12) : Instr := .addSubImm .W64 .SUBS .xzr src n false
private abbrev accumulated : Instr := .logicalShift .W64 .ORR (g 24) (g 24) .x0 .LSL 0

def instructions : List Instr :=
  [.stp .W64 (g 29) .lr (.PreIndex .sp (-112)), add (g 29) .sp 0,
   .stp .W64 (g 19) (g 20) (.Offset .sp 16), .stp .W64 (g 21) (g 22) (.Offset .sp 32),
   .stp .W64 (g 23) (g 24) (.Offset .sp 48), .stp .W64 (g 25) (g 26) (.Offset .sp 64),
   .stp .W64 (g 27) (g 28) (.Offset .sp 80),
   mov (g 19) .x0, mov (g 20) .x1, literal (g 24) 0,
   .ldr .W64 .X64 false (g 9) (.Offset (g 20) 8), cmp (g 9) 4, .bCond .NE 44,
   mov .x0 (g 19), .adr false .x1 (-3556), literal .x2 2, add .x3 (g 20) 16, literal .x4 4, .bl (-728),
   accumulated, .adr false (g 21) (-3576), literal (g 22) 3, .b 48,
   cmp (g 9) 6, .bCond .NE 108,
   mov .x0 (g 19), .adr false .x1 (-3596), literal .x2 3, add .x3 (g 20) 16, literal .x4 16, .bl (-776),
   accumulated, .adr false (g 21) (-3616), literal (g 22) 4,
   .ldr .W64 .X64 false (g 9) (.Offset (g 20) 0), .cbz .W64 false (g 9) 64,
   literal (g 10) 2, literal (g 11) 1, cmp (g 9) 256,
   .condSelect .W64 .CSEL (g 23) (g 11) (g 10) .CC,
   add .x0 .sp 96, mov .x1 (g 9), mov .x2 (g 23), .bl (-5692),
   mov .x0 (g 19), mov .x1 (g 21), mov .x2 (g 22), add .x3 .sp 96, mov .x4 (g 23), .bl (-852),
   accumulated, mov .x0 (g 24),
   .ldp .W64 false (g 27) (g 28) (.Offset .sp 80), .ldp .W64 false (g 25) (g 26) (.Offset .sp 64),
   .ldp .W64 false (g 23) (g 24) (.Offset .sp 48), .ldp .W64 false (g 21) (g 22) (.Offset .sp 32),
   .ldp .W64 false (g 19) (g 20) (.Offset .sp 16), .ldp .W64 false (g 29) .lr (.PostIndex .sp 112), .ret .lr]

abbrev Site := Fin 59
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 (4*i.val)
def entrySetPC (base : Address) : Address := base - 656#64
def storeBEPC (base : Address) : Address := base - 5520#64
def literalPC (base : Address) : Address := base - 3500#64
def program (base : Address) : Program := Program.ofWords base words

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]!

end Discv5.SetEndpoint.ARM64
