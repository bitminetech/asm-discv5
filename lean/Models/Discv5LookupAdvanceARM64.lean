import Models.Discv5LookupAdvanceImage
import Models.Discv5BucketARM64

namespace Discv5.LookupAdvance.ARM64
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
   .ldr .W64 .X64 false (r 9) (.Offset (r 19) 32),
   .cbz .W64 false (r 9) (244),
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 8),
   .moveWide .W64 .MOVZ (r 10) 41392 0,
   .moveWide .W64 .MOVK (r 10) 3 16,
   .moveWide .W64 .MOVK (r 10) 0 32,
   .moveWide .W64 .MOVK (r 10) 0 48,
   .addSubShift .W64 .ADD (r 9) (r 9) (r 10) .LSL 0,
   .addSubShift .W64 .SUB (r 9) (r 19) (r 9) .LSL 0,
   .moveWide .W64 .MOVZ (r 10) 1848 0,
   .dataProc2 .W64 .UDIV (r 24) (r 9) (r 10),
   .moveWide .W64 .MOVZ (r 20) 0 0,
   .moveWide .W64 .MOVZ (r 21) 0 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 19) 48),
   .addSubShift .W64 .SUBS .xzr (r 21) (r 9) .LSL 0,
   .bCond .CS (36),
   .moveWide .W64 .MOVZ (r 17) 112 0,
   .dataProc3 .W64 .MADD (r 22) (r 21) (r 17) (r 19),
   add 22 (r 22) 56,
   .ldr .W64 .X64 false (r 10) (.Offset (r 22) 104),
   .addSubImm .W64 .SUBS .xzr (r 10) 1 false,
   .condSelect .W64 .CSINC (r 20) (r 20) (r 20) .NE,
   add 21 (r 21) 1,
   .b (-40),
   .moveWide .W64 .MOVZ (r 21) 0 0,
   .moveWide .W64 .MOVZ (r 23) 0 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 19) 48),
   .addSubShift .W64 .SUBS .xzr (r 21) (r 9) .LSL 0,
   .bCond .CS (108),
   .moveWide .W64 .MOVZ (r 17) 112 0,
   .dataProc3 .W64 .MADD (r 22) (r 21) (r 17) (r 19),
   add 22 (r 22) 56,
   .ldr .W64 .X64 false (r 10) (.Offset (r 22) 104),
   .addSubImm .W64 .SUBS .xzr (r 10) 0 false,
   .bCond .NE (76),
   .addSubImm .W64 .SUBS .xzr (r 20) 3 false,
   .bCond .CS (64),
   mov 0 19,
   mov 1 22,
   .bl (-352),
   mov 3 1,
   mov 4 0,
   .moveWide .W64 .MOVZ (r 9) 259 0,
   .logicalShift .W64 .ORR (r 2) (r 9) (r 24) .LSL 16,
   mov 0 28,
   mov 1 22,
   .bl (-1484),
   .cbz .W64 false (r 0) (20),
   .moveWide .W64 .MOVZ (r 9) 1 0,
   .str .X64 (r 9) (.Offset (r 22) 104),
   add 20 (r 20) 1,
   .b (8),
   add 23 (r 23) 1,
   add 21 (r 21) 1,
   .b (-112),
   .logicalShift .W64 .ORR (r 9) (r 20) (r 23) .LSL 0,
   .cbz .W64 true (r 9) (24),
   .str .X64 .xzr (.Offset (r 19) 32),
   mov 0 28,
   mov 1 19,
   .ldr .W64 .X64 false (r 2) (.Offset (r 19) 40),
   .bl (-1880),
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80),
   .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48),
   .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16),
   .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 78
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | lookup_distances | request_start | emit_done
  deriving DecidableEq

def childOffset : Child → Address
  | .lookup_distances => 160
  | .request_start => 1264
  | .emit_done => 1600

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 48 => some .lookup_distances
  | 55 => some .request_start
  | 70 => some .emit_done
  | _ => none

end Discv5.LookupAdvance.ARM64
