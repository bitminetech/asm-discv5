import Models.Discv5NodesRecordImage
import Models.Discv5BucketARM64

namespace Discv5.NodesRecord.ARM64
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
private abbrev cmp (src : BitVec 5) (value : BitVec 12) : Instr := .addSubImm .W64 .SUBS .xzr (r src) value false

def instructions : List Instr :=
  [.stp .W64 (r 29) .lr (.PreIndex .sp (-96)), add 29 .sp 0,
   .stp .W64 (r 19) (r 20) (.Offset .sp 16), .stp .W64 (r 21) (r 22) (.Offset .sp 32),
   .stp .W64 (r 23) (r 24) (.Offset .sp 48), .stp .W64 (r 25) (r 26) (.Offset .sp 64),
   .stp .W64 (r 27) (r 28) (.Offset .sp 80),
   mov 28 0, mov 19 1, mov 20 2,
   mov 21 3, load 9 19 0, cmp 9 2,
   .bCond .NE 396, load 11 19 16, imm 23 1,
   cmp 11 55, .bCond .LS 24, .dataProc1 .W64 .CLZ (r 9) (r 11),
   imm 10 71, .addSubShift .W64 .SUB (r 9) (r 10) (r 9) .LSL 0, .bitfield .W64 .UBFM (r 9) (r 9) 3 63,
   add 23 (r 9) 1, plus 24 11 23, cmp 24 300,
   .bCond .HI 348, imm 22 10688, plus 22 28 22,
   store 24 22 16, imm 17 328, store 17 22 0,
   imm 17 24, store 17 22 8, load 1 19 8,
   imm 17 9408, plus 1 1 17, plus 1 1 28,
   .addSubShift .W64 .SUB (r 1) (r 1) (r 23) .LSL 0, add 0 (r 22) 24, mov 2 24,
   .bl (-15152), imm 1 13536, plus 1 28 1,
   imm 9 10240, store 9 1 0, mov 0 22,
   imm 2 2264, plus 2 28 2, .bl (-14128),
   .cbz .W64 true (r 0) 252, imm 0 2264, plus 0 28 0,
   imm 1 13240, plus 1 28 1, .bl (-8552),
   .cbz .W64 false (r 0) 228, imm 9 13240, plus 9 28 9,
   load 9 9 0, cmp 9 1024, .bCond .LS 208,
   mov 0 20, imm 1 2264, plus 1 28 1,
   .bl (-15104), .ldr .W32 .B8 false (r 10) (.Offset (r 20) 136), add 11 (r 20) 140,
   .cbz .W64 false (r 10) 180, .ldr .W32 .H16 false (r 12) (.PostIndex (r 11) 2), .addSubShift .W64 .SUBS .xzr (r 12) (r 0) .LSL 0,
   .bCond .EQ 12, .addSubImm .W64 .SUB (r 10) (r 10) 1 false, .b (-20),
   load 9 28 8, add 0 (r 9) 72, imm 1 2264,
   plus 1 28 1, imm 2 32, .bl (-15208),
   .cbz .W64 true (r 0) 132, imm 22 13168, plus 22 28 22,
   mov 0 22, imm 1 2264, plus 1 28 1,
   imm 2 32, .bl (-15336), add 0 (r 22) 32,
   imm 1 2296, plus 1 28 1, imm 2 33,
   .bl (-15356), .cbz .W64 false (r 21) 56, mov 0 21,
   mov 1 22, .bl (-3820), .cbz .W64 true (r 0) 40,
   mov 0 28, .bl (-4888), load 9 21 40,
   add 9 (r 9) 1, store 9 21 40, mov 0 28,
   mov 1 21, mov 2 22, .bl (-3636),
   mov 0 28, imm 1 2264, plus 1 28 1,
   imm 2 10688, plus 2 28 2, .bl (-6668),
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80), .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48), .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16), .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 119
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | copy | decode | endpoint | distance | equal | find | emit | insert | addNode
  deriving DecidableEq

def childOffset : Child → Address
  | .copy => 14992
  | .decode => 13936
  | .endpoint => 8336
  | .distance => 14848
  | .equal => 14896
  | .find => 3440
  | .emit => 4496
  | .insert => 3216
  | .addNode => 6224

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 40 => some .copy
  | 48 => some .decode
  | 54 => some .endpoint
  | 64 => some .distance
  | 78 => some .equal
  | 86 => some .copy
  | 91 => some .copy
  | 95 => some .find
  | 98 => some .emit
  | 105 => some .insert
  | 111 => some .addNode
  | _ => none

end Discv5.NodesRecord.ARM64
