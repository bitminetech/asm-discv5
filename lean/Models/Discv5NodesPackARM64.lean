import Models.Discv5NodesPackImage
import Models.Discv5BucketARM64

namespace Discv5.NodesPack.ARM64
open Arm64 Discv5.Baseline

private abbrev r : BitVec 5 → Reg := .gpr
private abbrev mov (dst src : BitVec 5) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0
private abbrev add (dst : BitVec 5) (src : Reg) (offset : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD (r dst) src offset false

def instructions : List Instr :=
  [.stp .W64 (r 29) .lr (.PreIndex .sp (-96)), add 29 .sp 0,
   .stp .W64 (r 19) (r 20) (.Offset .sp 16), .stp .W64 (r 21) (r 22) (.Offset .sp 32),
   .stp .W64 (r 23) (r 24) (.Offset .sp 48), .stp .W64 (r 25) (r 26) (.Offset .sp 64),
   .stp .W64 (r 27) (r 28) (.Offset .sp 80),
   mov 28 0,
   mov 19 1,
   mov 20 2,
   mov 21 3,
   .moveWide .W64 .MOVZ (r 22) 0 0,
   .moveWide .W64 .MOVZ (r 23) 0 0,
   mov 24 22,
   .moveWide .W64 .MOVZ (r 25) 0 0,
   .addSubShift .W64 .SUBS .xzr (r 22) (r 19) .LSL 0,
   .bCond .CS 48,
   .moveWide .W64 .MOVZ (r 9) 13408 0,
   .addSubShift .W64 .ADD (r 9) (r 28) (r 9) .LSL 0,
   .ldr .W64 .X64 false (r 1) (.RegOffset (r 9) (r 22) .UXTX 3),
   mov 0 28,
   .bl (-292),
   .addSubShift .W64 .ADD (r 9) (r 25) (r 1) .LSL 0,
   .addSubImm .W64 .SUBS .xzr (r 9) 1000 false,
   .bCond .HI 16,
   mov 25 9,
   add 22 (r 22) 1,
   .b (-48),
   add 23 (r 23) 1,
   .cbz .W64 false (r 20) 28,
   mov 0 28,
   mov 1 24,
   mov 2 22,
   mov 3 21,
   mov 4 25,
   .bl (-316),
   .addSubShift .W64 .SUBS .xzr (r 22) (r 19) .LSL 0,
   .bCond .CC (-96),
   mov 0 23,
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80), .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48), .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16), .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 46
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | record | send
  deriving DecidableEq

def childOffset : Child → Address
  | .record => 208
  | .send => 176

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 21 => some .record
  | 35 => some .send
  | _ => none

end Discv5.NodesPack.ARM64
