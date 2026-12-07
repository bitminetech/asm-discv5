import Models.Discv5EntrySetImage
import Models.Discv5CopyARM64
import Models.Discv5BucketARM64
import Reference.Discv5EntrySet

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)

abbrev Site := Fin 81

private abbrev g : BitVec 5 → Reg := .gpr
private abbrev move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def instructions : List Instr :=
  [.stp .W64 (g 29) (g 30) (.PreIndex .sp (-96)), .addSubImm .W64 .ADD (g 29) .sp 0 false,
   .stp .W64 (g 19) (g 20) (.Offset .sp 16), .stp .W64 (g 21) (g 22) (.Offset .sp 32),
   .stp .W64 (g 23) (g 24) (.Offset .sp 48), .stp .W64 (g 25) (g 26) (.Offset .sp 64),
   .stp .W64 (g 27) (g 28) (.Offset .sp 80), move (g 19) (g 0),
   move (g 20) (g 1), move (g 21) (g 2),
   move (g 22) (g 3), move (g 23) (g 4),
   .ldr .W64 .X64 false (g 25) (.Offset (g 19) 496), .moveWide .W64 .MOVZ (g 24) 0 0,
   .addSubShift .W64 .SUBS .xzr (g 24) (g 25) .LSL 0, .bCond .CS (92),
   .moveWide .W64 .MOVZ (g 9) 96 0, .dataProc3 .W64 .MADD (g 9) (g 24) (g 9) .xzr,
   .addSubImm .W64 .ADD (g 10) (g 19) 504 false, .addSubShift .W64 .ADD (g 10) (g 10) (g 9) .LSL 0,
   .ldr .W32 .B8 false (g 11) (.Offset (g 10) 0), .addSubImm .W64 .ADD (g 12) (g 10) 8 false,
   .moveWide .W64 .MOVZ (g 13) 0 0, .addSubShift .W64 .SUBS .xzr (g 13) (g 11) .LSL 0,
   .bCond .CS (40), .addSubShift .W64 .SUBS .xzr (g 13) (g 21) .LSL 0,
   .bCond .CS (60), .ldr .W32 .B8 false (g 14) (.RegOffset (g 12) (g 13) .UXTX 0),
   .ldr .W32 .B8 false (g 15) (.RegOffset (g 20) (g 13) .UXTX 0), .addSubShift .W32 .SUBS .xzr (g 14) (g 15) .LSL 0,
   .bCond .CC (24), .bCond .HI (40),
   .addSubImm .W64 .ADD (g 13) (g 13) 1 false, .b (-40),
   .addSubShift .W64 .SUBS .xzr (g 11) (g 21) .LSL 0, .bCond .EQ (88),
   .addSubImm .W64 .ADD (g 24) (g 24) 1 false, .b (-92),
   .addSubImm .W64 .SUBS .xzr (g 25) 16 false, .bCond .CS (136),
   .b (60), .addSubImm .W64 .SUBS .xzr (g 25) 16 false,
   .bCond .CS (124), move (g 26) (g 25),
   .addSubShift .W64 .SUBS .xzr (g 26) (g 24) .LSL 0, .bCond .LS (40),
   .moveWide .W64 .MOVZ (g 9) 96 0, .dataProc3 .W64 .MADD (g 9) (g 26) (g 9) .xzr,
   .addSubImm .W64 .ADD (g 0) (g 19) 504 false, .addSubShift .W64 .ADD (g 0) (g 0) (g 9) .LSL 0,
   .addSubImm .W64 .SUB (g 1) (g 0) 96 false, .moveWide .W64 .MOVZ (g 2) 96 0,
   .bl (-5312), .addSubImm .W64 .SUB (g 26) (g 26) 1 false,
   .b (-40), .addSubImm .W64 .ADD (g 25) (g 25) 1 false,
   .str .X64 (g 25) (.Offset (g 19) 496), .moveWide .W64 .MOVZ (g 9) 96 0,
   .dataProc3 .W64 .MADD (g 9) (g 24) (g 9) .xzr, .addSubImm .W64 .ADD (g 26) (g 19) 504 false,
   .addSubShift .W64 .ADD (g 26) (g 26) (g 9) .LSL 0, .str .B8 (g 21) (.Offset (g 26) 0),
   .str .B8 (g 23) (.Offset (g 26) 1), .addSubImm .W64 .ADD (g 0) (g 26) 8 false,
   move (g 1) (g 20), move (g 2) (g 21),
   .bl (-5368), .addSubImm .W64 .ADD (g 0) (g 26) 24 false,
   move (g 1) (g 22), move (g 2) (g 23),
   .bl (-5384), .moveWide .W64 .MOVZ (g 0) 0 0,
   .b (8), .moveWide .W64 .MOVZ (g 0) 1 0,
   .ldp .W64 false (g 27) (g 28) (.Offset .sp 80), .ldp .W64 false (g 25) (g 26) (.Offset .sp 64),
   .ldp .W64 false (g 23) (g 24) (.Offset .sp 48), .ldp .W64 false (g 21) (g 22) (.Offset .sp 32),
   .ldp .W64 false (g 19) (g 20) (.Offset .sp 16), .ldp .W64 false (g 29) (g 30) (.PostIndex .sp (96)),
   .ret .lr]

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 (4 * i.val)
def program (base : Address) : Program := Program.ofWords base arm64Words
def copyPC (base : Address) : Address := base - 5104#64

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ i : Site, (sitePC base i).toNat % 4 = 0 ∧ memory.canExec (sitePC base i) 4 = true ∧
    memory.read32 (sitePC base i) = arm64Words[i.val]!

def observe (s : State) (i : Instr) : Access :=
  match i with
  | .ldr _ width _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, width.bytes), none⟩
  | .str width _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, width.bytes)⟩
  | _ => Discv5.Bucket.ARM64.observe s i

end Discv5.EntrySet.ARM64
