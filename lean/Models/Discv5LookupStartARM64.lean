import Models.Discv5LookupStartImage
import Models.Discv5BucketARM64

namespace Discv5.LookupStart.ARM64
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
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 8),
   .moveWide .W64 .MOVZ (r 10) 41392 0,
   .moveWide .W64 .MOVK (r 10) 3 16,
   .moveWide .W64 .MOVK (r 10) 0 32,
   .moveWide .W64 .MOVK (r 10) 0 48,
   .addSubShift .W64 .ADD (r 20) (r 9) (r 10) .LSL 0,
   .moveWide .W64 .MOVZ (r 21) 4 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 20) 32),
   .cbz .W64 false (r 9) (36),
   add 20 (r 20) 1848,
   .addSubImm .W64 .SUBS (r 21) (r 21) 1 false,
   .bCond .NE (-16),
   mov 0 28,
   mov 1 19,
   .moveWide .W64 .MOVZ (r 2) 0 0,
   .bl (-2016),
   .b (104),
   mov 0 20,
   .moveWide .W64 .MOVZ (r 1) 1848 0,
   .bl (-12624),
   mov 0 20,
   mov 1 19,
   .moveWide .W64 .MOVZ (r 2) 32 0,
   .bl (-12688),
   .moveWide .W64 .MOVZ (r 9) 1 0,
   .str .X64 (r 9) (.Offset (r 20) 32),
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 8),
   add 22 (r 9) 2096,
   .moveWide .W64 .MOVZ (r 23) 442 0,
   .ldr .W32 .B8 false (r 9) (.Offset (r 22) 104),
   .addSubImm .W32 .SUBS .xzr (r 9) 1 false,
   .bCond .NE (20),
   mov 0 28,
   mov 1 20,
   mov 2 22,
   .bl (-960),
   add 22 (r 22) 448,
   .addSubImm .W64 .SUBS (r 23) (r 23) 1 false,
   .bCond .NE (-36),
   mov 0 28,
   mov 1 20,
   .bl (-520),
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80),
   .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48),
   .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16),
   .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 58
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | emit_done | zero | copy | candidate_insert | lookup_advance
  deriving DecidableEq

def childOffset : Child → Address
  | .emit_done => 1920
  | .zero => 12512
  | .copy => 12560
  | .candidate_insert => 784
  | .lookup_advance => 320

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 24 => some .emit_done
  | 28 => some .zero
  | 32 => some .copy
  | 44 => some .candidate_insert
  | 50 => some .lookup_advance
  | _ => none

end Discv5.LookupStart.ARM64
