import Models.Discv5SendMessageImage
import Models.Discv5BucketARM64

namespace Discv5.SendMessage.ARM64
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

def instructions : List Instr :=
  [.stp .W64 (r 29) .lr (.PreIndex .sp (-96)), add 29 .sp 0,
   .stp .W64 (r 19) (r 20) (.Offset .sp 16), .stp .W64 (r 21) (r 22) (.Offset .sp 32),
   .stp .W64 (r 23) (r 24) (.Offset .sp 48), .stp .W64 (r 25) (r 26) (.Offset .sp 64),
   .stp .W64 (r 27) (r 28) (.Offset .sp 80),
   mov 28 0, mov 19 1, mov 20 2,
   load 23 28 8, imm 22 1200, plus 22 28 22,
   imm 9 0, store 9 22 32, mov 0 23,
   add 1 (r 22) 0, imm 2 16, .bl (-8856),
   add 0 (r 22) 40, add 1 (r 23) 72, imm 2 32,
   .bl (-9592), mov 0 28, mov 1 19,
   mov 2 20, .bl (-2824), mov 21 0,
   .cbz .W64 false (r 21) 76, load 9 21 104, add 9 (r 9) 1,
   store 9 21 104, load 10 28 24, add 10 (r 10) 1,
   store 10 21 64, add 0 (r 22) 16, mov 1 9,
   imm 2 4, .bl (-9416), mov 0 23,
   add 1 (r 22) 20, imm 2 8, .bl (-8952),
   add 2 (r 21) 72, imm 3 5472, plus 3 28 3,
   .b 100, mov 0 23, add 1 (r 22) 16,
   imm 2 12, .bl (-8984), mov 0 23,
   imm 1 13064, plus 1 28 1, imm 2 16,
   .bl (-9004), imm 24 13096, plus 24 28 24,
   imm 9 4, store 9 24 16, imm 17 48,
   store 17 24 0, imm 17 24, store 17 24 8,
   mov 0 23, add 1 (r 24) 24, imm 2 4,
   .bl (-9052), imm 2 13064, plus 2 28 2,
   mov 3 24, imm 4 6776, plus 4 28 4,
   .str .X64 .xzr (.Offset (r 4) 16), imm 17 1304, store 17 4 0,
   imm 17 24, store 17 4 8, mov 0 22,
   mov 1 19, .bl (-6176), .cbz .W64 true (r 0) 16,
   mov 0 28, mov 1 20, .bl (-3328),
   add 0 (r 22) 16,
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80), .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48), .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16), .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 93
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | random | copy | find | storeBE | encode | send
  deriving DecidableEq

def childOffset : Child → Address
  | .random => 8784
  | .copy => 9504
  | .find => 2720
  | .storeBE => 9264
  | .encode => 5856
  | .send => 2992

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 18 => some .random
  | 22 => some .copy
  | 26 => some .find
  | 38 => some .storeBE
  | 42 => some .random
  | 50 => some .random
  | 55 => some .random
  | 67 => some .random
  | 80 => some .encode
  | 84 => some .send
  | _ => none

end Discv5.SendMessage.ARM64
