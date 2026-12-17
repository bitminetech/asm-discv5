import Models.Discv5NodesSendImage
import Models.Discv5BucketARM64

namespace Discv5.NodesSend.ARM64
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
   mov 22 4,
   .bl (-816),
   mov 1 21,
   .bl (-13768),
   mov 1 22,
   .moveWide .W64 .MOVZ (r 2) 192 0,
   .bl (-13988),
   mov 23 0,
   .addSubShift .W64 .SUBS .xzr (r 19) (r 20) .LSL 0,
   .bCond .CS 52,
   .moveWide .W64 .MOVZ (r 9) 13408 0,
   .addSubShift .W64 .ADD (r 9) (r 28) (r 9) .LSL 0,
   .ldr .W64 .X64 false (r 1) (.RegOffset (r 9) (r 19) .UXTX 3),
   mov 0 28,
   .bl (-132),
   mov 2 1,
   mov 1 0,
   mov 0 23,
   .bl (-14308),
   mov 23 0,
   add 19 (r 19) 1,
   .b (-52),
   mov 0 28,
   .moveWide .W64 .MOVZ (r 1) 4 0,
   mov 2 23,
   .bl (-992),
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80), .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48), .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16), .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 44
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | identifier | scalar | header | record | copy | reply
  deriving DecidableEq

def childOffset : Child → Address
  | .identifier => 768
  | .scalar => 13712
  | .header => 13920
  | .record => 32
  | .copy => 14192
  | .reply => 848

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 12 => some .identifier
  | 14 => some .scalar
  | 17 => some .header
  | 25 => some .record
  | 29 => some .copy
  | 36 => some .reply
  | _ => none

end Discv5.NodesSend.ARM64
