import Models.Discv5RequestEndImage
import Models.Discv5BucketARM64

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline

private abbrev r : BitVec 5 → Reg := .gpr
private abbrev mov (dst src : BitVec 5) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0
private abbrev add (dst : BitVec 5) (src : Reg) (offset : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD (r dst) src offset false

def instructions : List Instr :=
  [.stp .W64 (r 29) .lr (.PreIndex .sp (-96)),
   add 29 .sp 0,
   .stp .W64 (r 19) (r 20) (.Offset .sp 16),
   .stp .W64 (r 21) (r 22) (.Offset .sp 32),
   .stp .W64 (r 23) (r 24) (.Offset .sp 48),
   .stp .W64 (r 25) (r 26) (.Offset .sp 64),
   .stp .W64 (r 27) (r 28) (.Offset .sp 80),
   mov 28 0,
   mov 19 1,
   mov 20 2,
   .str .B8 .xzr (.Offset (r 19) 124),
   .ldr .W32 .B8 false (r 21) (.Offset (r 19) 126),
   .addSubImm .W32 .SUBS .xzr (r 21) 2 false,
   .bCond .NE (100),
   mov 0 28,
   mov 1 19,
   .bl (-3424),
   .cbz .W64 false (r 0) (188),
   mov 22 0,
   .str .B8 .xzr (.Offset (r 22) 108),
   .cbz .W64 false (r 20) (20),
   .moveWide .W32 .MOVZ (r 9) 1 0,
   .str .B8 (r 9) (.Offset (r 22) 106),
   .str .B8 .xzr (.Offset (r 22) 107),
   .b (160),
   .ldr .W32 .B8 false (r 9) (.Offset (r 22) 107),
   .addSubImm .W32 .ADD (r 9) (r 9) 1 false,
   .str .B8 (r 9) (.Offset (r 22) 107),
   .ldr .W64 .X64 false (r 10) (.Offset (r 28) 24),
   .str .X64 (r 10) (.Offset (r 22) 128),
   .ldr .W32 .B8 false (r 10) (.Offset (r 22) 106),
   .cbz .W32 false (r 10) (12),
   .addSubImm .W32 .SUBS .xzr (r 9) 3 false,
   .bCond .CC (124),
   mov 0 28,
   mov 1 22,
   .bl (-2192),
   .b (108),
   .addSubImm .W32 .SUBS .xzr (r 21) 1 false,
   .bCond .NE (100),
   .ldr .W32 .B8 false (r 9) (.Offset (r 19) 127),
   .moveWide .W64 .MOVZ (r 10) 1848 0,
   .dataProc3 .W64 .MADD (r 9) (r 9) (r 10) .xzr,
   .ldr .W64 .X64 false (r 10) (.Offset (r 28) 8),
   .moveWide .W64 .MOVZ (r 11) 41392 0,
   .moveWide .W64 .MOVK (r 11) 3 16,
   .moveWide .W64 .MOVK (r 11) 0 32,
   .moveWide .W64 .MOVK (r 11) 0 48,
   .addSubShift .W64 .ADD (r 10) (r 10) (r 11) .LSL 0,
   .addSubShift .W64 .ADD (r 22) (r 10) (r 9) .LSL 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 22) 32),
   .cbz .W64 false (r 9) (52),
   mov 0 22,
   mov 1 19,
   .bl (72),
   .cbz .W64 false (r 0) (24),
   .moveWide .W64 .MOVZ (r 9) 3 0,
   .moveWide .W64 .MOVZ (r 10) 2 0,
   .addSubImm .W64 .SUBS .xzr (r 20) 0 false,
   .condSelect .W64 .CSEL (r 9) (r 10) (r 9) .NE,
   .str .X64 (r 9) (.Offset (r 0) 104),
   mov 0 28,
   mov 1 22,
   .bl (724),
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80),
   .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48),
   .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16),
   .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 71
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | node_find | node_remove | candidate_find | lookup_advance
  deriving DecidableEq

def childOffset : Child → Address
  | .node_find => 3360
  | .node_remove => 2048
  | .candidate_find => -288
  | .lookup_advance => -976

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 16 => some .node_find
  | 36 => some .node_remove
  | 54 => some .candidate_find
  | 63 => some .lookup_advance
  | _ => none

end Discv5.RequestEnd.ARM64
