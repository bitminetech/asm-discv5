import Models.Discv5RequestsResendImage
import Models.Discv5BucketARM64

namespace Discv5.RequestsResend.ARM64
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
   .moveWide .W64 .MOVZ (r 10) 36528 0,
   .moveWide .W64 .MOVK (r 10) 3 16,
   .moveWide .W64 .MOVK (r 10) 0 32,
   .moveWide .W64 .MOVK (r 10) 0 48,
   .addSubShift .W64 .ADD (r 20) (r 9) (r 10) .LSL 0,
   .moveWide .W64 .MOVZ (r 21) 32 0,
   .addSubShift .W64 .SUBS .xzr (r 20) (r 19) .LSL 0,
   .bCond .EQ 112,
   .ldr .W32 .B8 false (r 9) (.Offset (r 20) 124),
   .addSubImm .W32 .SUBS .xzr (r 9) 1 false,
   .bCond .NE 100,
   mov 0 20,
   mov 1 19,
   .moveWide .W64 .MOVZ (r 2) 32 0,
   .bl (-16768),
   .cbz .W64 false (r 0) 80,
   add 0 (r 20) 72,
   add 1 (r 19) 72,
   .moveWide .W64 .MOVZ (r 2) 32 0,
   .bl (-16788),
   .cbz .W64 false (r 0) 60,
   mov 0 28,
   mov 1 20,
   .bl (-6148),
   mov 0 28,
   mov 1 20,
   add 2 (r 20) 72,
   .bl (-7412),
   mov 1 0,
   add 0 (r 20) 112,
   .moveWide .W64 .MOVZ (r 2) 12 0,
   .bl (-16932),
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 24),
   add 9 (r 9) 1000,
   .str .X64 (r 9) (.Offset (r 20) 128),
   add 20 (r 20) 152,
   .addSubImm .W64 .SUBS (r 21) (r 21) 1 false,
   .bCond .NE (-124),
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80),
   .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48),
   .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16),
   .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 55
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | equalBytes | message | send | copy
  deriving DecidableEq

def childOffset : Child → Address
  | .equalBytes => 16672
  | .message => 6016
  | .send => 7264
  | .copy => 16768

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 24 => some .equalBytes
  | 29 => some .equalBytes
  | 33 => some .message
  | 37 => some .send
  | 41 => some .copy
  | _ => none

end Discv5.RequestsResend.ARM64
