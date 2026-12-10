import Models.Discv5NodeAddARM64Image
import Models.Discv5BucketARM64
import Reference.Discv5NodeAdd

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

private abbrev r : BitVec 5 → Reg := .gpr
private abbrev mov (dst src : BitVec 5) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0
private abbrev imm (dst : BitVec 5) (value : BitVec 16) : Instr := .moveWide .W64 .MOVZ (r dst) value 0
private abbrev byteImm (dst : BitVec 5) (value : BitVec 16) : Instr := .moveWide .W32 .MOVZ (r dst) value 0
private abbrev add (dst : BitVec 5) (src : Reg) (offset : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD (r dst) src offset false
private abbrev load (dst src : BitVec 5) (offset : Address) : Instr :=
  .ldr .W64 .X64 false (r dst) (.Offset (r src) offset)
private abbrev loadByte (dst src : BitVec 5) (offset : Address) : Instr :=
  .ldr .W32 .B8 false (r dst) (.Offset (r src) offset)
private abbrev store (src dst : BitVec 5) (offset : Address) : Instr :=
  .str .X64 (r src) (.Offset (r dst) offset)
private abbrev storeByte (src dst : BitVec 5) (offset : Address) : Instr :=
  .str .B8 (r src) (.Offset (r dst) offset)
private abbrev cbz (src : BitVec 5) (offset : Address) : Instr := .cbz .W64 false (r src) offset
private abbrev cbnz (src : BitVec 5) (offset : Address) : Instr := .cbz .W64 true (r src) offset
private abbrev cmp (src : BitVec 5) (value : BitVec 12) : Instr := .addSubImm .W64 .SUBS .xzr (r src) value false

def instructions : List Instr :=
  [.stp .W64 (r 29) .lr (.PreIndex .sp (-128)), add 29 .sp 0,
   .stp .W64 (r 19) (r 20) (.Offset .sp 16), .stp .W64 (r 21) (r 22) (.Offset .sp 32),
   .stp .W64 (r 23) (r 24) (.Offset .sp 48), .stp .W64 (r 25) (r 26) (.Offset .sp 64),
   .stp .W64 (r 27) (r 28) (.Offset .sp 80),
   mov 28 0, mov 19 1, mov 20 2,
   mov 0 19, add 1 .sp 96, .bl (-2160), cbz 0 364,
   load 9 28 8, add 0 (r 9) 72, mov 1 19, imm 2 32, .bl (-8744),
   mov 9 0, imm 0 0, cbnz 9 332,
   mov 0 28, mov 1 19, .bl (-960), mov 21 0, cbz 21 56,
   load 9 21 112, load 10 19 72, .addSubShift .W64 .SUBS .xzr (r 10) (r 9) .LSL 0,
   .bCond .LS 296,
   mov 0 28, add 1 .sp 96, loadByte 2 21 105, mov 3 21, .bl (-444),
   mov 9 0, mov 0 21, cbz 9 264, .b 176,
   load 0 28 8, mov 1 19, .bl (-1112), mov 22 0,
   mov 0 28, add 1 .sp 96, mov 2 22, imm 3 0, .bl (-496), cbz 0 220,
   mov 0 28, mov 1 22, imm 2 1, .bl (-948), mov 21 1,
   cmp 0 16, .bCond .CS 12, byteImm 23 1, .b 40,
   mov 0 28, mov 1 22, imm 2 2, .bl (-984), mov 21 1,
   cmp 0 10, .bCond .CC 8, mov 21 2, byteImm 23 2,
   imm 0 0, cbz 21 140, mov 0 21, imm 1 448, .bl (-9008),
   storeByte 23 21 104, storeByte 22 21 105, load 9 28 24, store 9 21 120,
   store 9 21 128, load 10 28 8, load 11 10 168, cbnz 11 12,
   add 9 (r 9) 1000, store 9 10 168,
   mov 0 21, mov 1 19, imm 2 32, .bl (-9112),
   add 0 (r 21) 32, add 1 (r 19) 32, imm 2 33, .bl (-9128),
   add 0 (r 21) 72, add 1 .sp 96, imm 2 32, .bl (-9144),
   load 9 19 72, store 9 21 112, load 2 20 16, store 2 21 136,
   load 9 20 8, .addSubShift .W64 .ADD .x1 (r 20) (r 9) .LSL 0, add 0 (r 21) 144,
   .bl (-9176), mov 0 21,
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80), .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48), .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16), .ldp .W64 false (r 29) .lr (.PostIndex .sp 128),
   .ret .lr]

abbrev Site := Fin 111
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | endpoint | equal | find | fits | bucket | count | zero | copy
  deriving DecidableEq

def childOffset : Child → Address
  | .endpoint => 2112
  | .equal => 8672
  | .find => 864
  | .fits => 304
  | .bucket => 944
  | .count => 736
  | .zero => 8720
  | .copy => 8768

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 12 => some .endpoint
  | 18 => some .equal
  | 24 => some .find
  | 35 | 48 => some .fits
  | 42 => some .bucket
  | 53 | 62 => some .count
  | 72 => some .zero
  | 86 | 90 | 94 | 102 => some .copy
  | _ => none

end Discv5.NodeAdd.ARM64
