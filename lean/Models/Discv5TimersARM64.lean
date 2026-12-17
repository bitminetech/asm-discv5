import Models.Discv5TimersImage
import Models.Discv5BucketARM64

namespace Discv5.Timers.ARM64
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
   .ldr .W64 .X64 false (r 19) (.Offset (r 28) 8),
   .ldr .W64 .X64 false (r 22) (.Offset (r 28) 24),
   .moveWide .W64 .MOVZ (r 9) 36528 0,
   .moveWide .W64 .MOVK (r 9) 3 16,
   .moveWide .W64 .MOVK (r 9) 0 32,
   .moveWide .W64 .MOVK (r 9) 0 48,
   .addSubShift .W64 .ADD (r 20) (r 19) (r 9) .LSL 0,
   .moveWide .W64 .MOVZ (r 21) 32 0,
   .ldr .W32 .B8 false (r 9) (.Offset (r 20) 124),
   .cbz .W32 false (r 9) (40),
   .ldr .W64 .X64 false (r 9) (.Offset (r 20) 128),
   .addSubShift .W64 .SUBS .xzr (r 9) (r 22) .LSL 0,
   .bCond .HI (28),
   .ldr .W32 .B8 false (r 9) (.Offset (r 20) 137),
   .addSubImm .W32 .SUBS .xzr (r 9) 0 false,
   .condSelect .W64 .CSINC (r 2) .xzr .xzr .EQ,
   mov 0 28,
   mov 1 20,
   .bl (-7064),
   add 20 (r 20) 152,
   .addSubImm .W64 .SUBS (r 21) (r 21) 1 false,
   .bCond .NE (-52),
   .ldr .W64 .X64 false (r 9) (.Offset (r 19) 160),
   .addSubShift .W64 .SUBS .xzr (r 9) (r 22) .LSL 0,
   .bCond .HI (140),
   add 9 (r 22) 1000,
   .str .X64 (r 9) (.Offset (r 19) 160),
   add 20 (r 19) 2096,
   .moveWide .W64 .MOVZ (r 21) 442 0,
   .moveWide .W64 .MOVZ (r 23) 0 0,
   .ldr .W32 .B8 false (r 9) (.Offset (r 20) 104),
   .addSubImm .W32 .SUBS .xzr (r 9) 1 false,
   .bCond .NE (44),
   .ldr .W32 .B8 false (r 9) (.Offset (r 20) 108),
   .cbz .W32 true (r 9) (36),
   .ldr .W64 .X64 false (r 9) (.Offset (r 20) 128),
   .addSubShift .W64 .SUBS .xzr (r 9) (r 22) .LSL 0,
   .bCond .HI (24),
   .cbz .W64 false (r 23) (16),
   .ldr .W64 .X64 false (r 10) (.Offset (r 23) 128),
   .addSubShift .W64 .SUBS .xzr (r 9) (r 10) .LSL 0,
   .bCond .CS (8),
   mov 23 20,
   add 20 (r 20) 448,
   .addSubImm .W64 .SUBS (r 21) (r 21) 1 false,
   .bCond .NE (-60),
   .cbz .W64 false (r 23) (52),
   mov 0 28,
   mov 1 23,
   .moveWide .W64 .MOVZ (r 2) 513 0,
   .moveWide .W64 .MOVZ (r 3) 0 0,
   .moveWide .W64 .MOVZ (r 4) 0 0,
   .bl (-7488),
   .cbz .W64 false (r 0) (24),
   .moveWide .W32 .MOVZ (r 9) 1 0,
   .str .B8 (r 9) (.Offset (r 23) 108),
   .moveWide .W64 .MOVZ (r 9) 30000 0,
   .addSubShift .W64 .ADD (r 9) (r 22) (r 9) .LSL 0,
   .str .X64 (r 9) (.Offset (r 23) 128),
   .ldr .W64 .X64 false (r 9) (.Offset (r 19) 168),
   .cbz .W64 false (r 9) (48),
   .addSubShift .W64 .SUBS .xzr (r 9) (r 22) .LSL 0,
   .bCond .HI (40),
   .moveWide .W64 .MOVZ (r 10) 30528 0,
   .moveWide .W64 .MOVK (r 10) 27 16,
   .moveWide .W64 .MOVK (r 10) 0 32,
   .moveWide .W64 .MOVK (r 10) 0 48,
   .addSubShift .W64 .ADD (r 9) (r 22) (r 10) .LSL 0,
   .str .X64 (r 9) (.Offset (r 19) 168),
   mov 0 28,
   add 1 (r 19) 72,
   .bl (-5980),
   .moveWide .W64 .MOVZ (r 9) 41392 0,
   .moveWide .W64 .MOVK (r 9) 3 16,
   .moveWide .W64 .MOVK (r 9) 0 32,
   .moveWide .W64 .MOVK (r 9) 0 48,
   .addSubShift .W64 .ADD (r 20) (r 19) (r 9) .LSL 0,
   .moveWide .W64 .MOVZ (r 21) 4 0,
   mov 0 28,
   mov 1 20,
   .bl (-6336),
   add 20 (r 20) 1848,
   .addSubImm .W64 .SUBS (r 21) (r 21) 1 false,
   .bCond .NE (-20),
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80),
   .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48),
   .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16),
   .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 99
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | request_end | request_start | lookup_start | lookup_advance
  deriving DecidableEq

def childOffset : Child → Address
  | .request_end => 6960
  | .request_start => 7248
  | .lookup_start => 5664
  | .lookup_advance => 5984

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 26 => some .request_end
  | 60 => some .request_start
  | 79 => some .lookup_start
  | 88 => some .lookup_advance
  | _ => none

end Discv5.Timers.ARM64
