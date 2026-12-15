import Models.Discv5OnAddNodeImage
import Models.Discv5BucketARM64

namespace Discv5.OnAddNode.ARM64
open Arm64 Discv5.Baseline

private abbrev r : BitVec 5 → Reg := .gpr
private abbrev mov (dst src : BitVec 5) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0
private abbrev imm (dst : BitVec 5) (value : BitVec 16) : Instr := .moveWide .W64 .MOVZ (r dst) value 0
private abbrev plus (d x y : BitVec 5) : Instr := .addSubShift .W64 .ADD (r d) (r x) (r y) .LSL 0
private abbrev add (dst : BitVec 5) (src : Reg) (offset : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD (r dst) src offset false
private abbrev load (dst src : BitVec 5) (offset : Address) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r src) offset)
private abbrev store (src dst : BitVec 5) (offset : Address) : Instr :=
  .str .X64 (r src) (.Offset (r dst) offset)
private abbrev cbnz (src : BitVec 5) (offset : Address) : Instr := .cbz .W64 true (r src) offset
private abbrev cmp (src : BitVec 5) (value : BitVec 12) : Instr := .addSubImm .W64 .SUBS .xzr (r src) value false

def instructions : List Instr :=
  [.stp .W64 (r 29) .lr (.PreIndex .sp (-96)), add 29 .sp 0,
   .stp .W64 (r 19) (r 20) (.Offset .sp 16), .stp .W64 (r 21) (r 22) (.Offset .sp 32),
   .stp .W64 (r 23) (r 24) (.Offset .sp 48), .stp .W64 (r 25) (r 26) (.Offset .sp 64),
   .stp .W64 (r 27) (r 28) (.Offset .sp 80),
   mov 28 0, mov 19 1, load 20 19 16, cmp 20 300, .bCond .HI 104,
   imm 21 10688, plus 21 28 21, store 20 21 16, imm 17 328, store 17 21 0, imm 17 24,
   store 17 21 8, add 0 (r 21) 24, add 1 (r 19) 24, mov 2 20, .bl (-17704),
   imm 1 13536, plus 1 28 1, imm 9 10240, store 9 1 0, mov 0 21, imm 2 2264,
   plus 2 28 2, .bl (-16680), cbnz 0 24, mov 0 28, imm 1 2264, plus 1 28 1, mov 2 21,
   .bl (-8992),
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
  | copy | decode | addNode
  deriving DecidableEq

def childOffset : Child → Address
  | .copy => 17616
  | .decode => 16560
  | .addNode => 8848

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 22 => some .copy
  | 30 => some .decode
  | 36 => some .addNode
  | _ => none

end Discv5.OnAddNode.ARM64
