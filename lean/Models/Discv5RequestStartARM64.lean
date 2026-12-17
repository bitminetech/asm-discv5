import Models.Discv5RequestStartImage
import Models.Discv5BucketARM64

namespace Discv5.RequestStart.ARM64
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
   mov 21 3,
   mov 22 4,
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 8),
   .moveWide .W64 .MOVZ (r 10) 36528 0,
   .moveWide .W64 .MOVK (r 10) 3 16,
   .moveWide .W64 .MOVK (r 10) 0 32,
   .moveWide .W64 .MOVK (r 10) 0 48,
   .addSubShift .W64 .ADD (r 23) (r 9) (r 10) .LSL 0,
   .moveWide .W64 .MOVZ (r 24) 32 0,
   .ldr .W32 .B8 false (r 9) (.Offset (r 23) 124),
   .cbz .W32 false (r 9) 24,
   add 23 (r 23) 152,
   .addSubImm .W64 .SUBS (r 24) (r 24) 1 false,
   .bCond .NE (-16),
   .moveWide .W64 .MOVZ (r 0) 0 0,
   .b 156,
   mov 0 23,
   .moveWide .W64 .MOVZ (r 1) 152 0,
   .bl (-11040),
   mov 0 23,
   mov 1 19,
   .moveWide .W64 .MOVZ (r 2) 104 0,
   .bl (-11104),
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 8),
   .ldr .W64 .X64 false (r 10) (.Offset (r 9) 176),
   add 10 (r 10) 1,
   .str .X64 (r 10) (.Offset (r 9) 176),
   .str .X64 (r 10) (.Offset (r 23) 104),
   .moveWide .W32 .MOVZ (r 9) 1 0,
   .str .B8 (r 9) (.Offset (r 23) 124),
   .str .B8 (r 20) (.Offset (r 23) 125),
   .bitfield .W64 .UBFM (r 9) (r 20) 8 63,
   .str .B8 (r 9) (.Offset (r 23) 126),
   .bitfield .W64 .UBFM (r 9) (r 20) 16 63,
   .str .B8 (r 9) (.Offset (r 23) 127),
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 24),
   add 9 (r 9) 1000,
   .str .X64 (r 9) (.Offset (r 23) 128),
   .str .B8 (r 21) (.Offset (r 23) 136),
   .str .W32 (r 22) (.Offset (r 23) 140),
   .bitfield .W64 .UBFM (r 9) (r 22) 32 63,
   .str .H16 (r 9) (.Offset (r 23) 144),
   mov 0 28,
   mov 1 23,
   .bl (-440),
   mov 0 28,
   mov 1 23,
   add 2 (r 23) 72,
   .bl (-1704),
   mov 1 0,
   add 0 (r 23) 112,
   .moveWide .W64 .MOVZ (r 2) 12 0,
   .bl (-11224),
   mov 0 23,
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
  | zero | copy | message | send
  deriving DecidableEq

def childOffset : Child → Address
  | .zero => 10928
  | .copy => 10976
  | .message => 224
  | .send => 1472

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 28 => some .zero
  | 32 => some .copy
  | 54 => some .message
  | 58 => some .send
  | 62 => some .copy
  | _ => none

end Discv5.RequestStart.ARM64
