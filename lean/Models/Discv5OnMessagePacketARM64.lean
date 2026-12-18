import Models.Discv5OnMessagePacketImage
import Models.Discv5BucketARM64

namespace Discv5.OnMessagePacket.ARM64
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
   .addSubImm .W64 .ADD (r 19) (r 28) 176 false,
   .addSubImm .W64 .ADD (r 20) (r 28) 32 false,
   mov 1 19,
   mov 2 20,
   .bl (-9216),
   .cbz .W64 false (r 0) (64),
   mov 21 0,
   .addSubImm .W64 .ADD (r 0) (r 28) 136 false,
   .addSubImm .W64 .ADD (r 1) (r 21) 88 false,
   .moveWide .W64 .MOVZ (r 2) 8080 0,
   .addSubShift .W64 .ADD (r 2) (r 28) (r 2) .LSL 0,
   .moveWide .W64 .MOVZ (r 3) 5472 0,
   .addSubShift .W64 .ADD (r 3) (r 28) (r 3) .LSL 0,
   .bl (-12596),
   .cbz .W64 true (r 0) (28),
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 24),
   .addSubImm .W64 .ADD (r 9) (r 9) 1 false,
   .str .X64 (r 9) (.Offset (r 21) 64),
   mov 0 28,
   .bl (-3084),
   .b (80),
   mov 0 28,
   mov 1 19,
   mov 2 20,
   .moveWide .W64 .MOVZ (r 3) 0 0,
   .bl (-8884),
   mov 21 0,
   .cbz .W64 true (r 21) (40),
   mov 0 28,
   mov 1 19,
   mov 2 20,
   .moveWide .W64 .MOVZ (r 3) 1 0,
   .bl (-8912),
   mov 21 0,
   mov 1 21,
   mov 0 28,
   .bl (-6240),
   mov 0 28,
   mov 1 21,
   .bl (-5996),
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
  | session_find | message_decrypt | handle_message | challenge_find | challenge_new | send_whoareyou
  deriving DecidableEq

/-- Distances from the linked entry to each called symbol. -/
def childOffset : Child → Address
  | .session_find => 9168
  | .message_decrypt => 12512
  | .handle_message => 2976
  | .challenge_find => 8752
  | .challenge_new => 6064
  | .send_whoareyou => 5808

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 12 => some .session_find
  | 21 => some .message_decrypt
  | 27 => some .handle_message
  | 33 => some .challenge_find
  | 40 => some .challenge_find
  | 44 => some .challenge_new
  | 47 => some .send_whoareyou
  | _ => none

end Discv5.OnMessagePacket.ARM64
