import Models.Discv5OnHandshakeImage
import Models.Discv5BucketARM64

namespace Discv5.OnHandshake.ARM64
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
   .ldr .W64 .X64 false (r 21) (.Offset (r 28) 8),
   add 22 (r 28) 176,
   mov 1 22,
   add 2 (r 28) 32,
   .moveWide .W64 .MOVZ (r 3) 0 0,
   .bl (-9844),
   .cbz .W64 false (r 0) 340,
   .logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0,
   .moveWide .W64 .MOVZ (r 23) 0 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 352),
   .cbz .W64 false (r 9) 80,
   .moveWide .W64 .MOVZ (r 1) 13536 0,
   .addSubShift .W64 .ADD (r 1) (r 28) (r 1) .LSL 0,
   .moveWide .W64 .MOVZ (r 9) 10240 0,
   .str .X64 (r 9) (.Offset (r 1) 0),
   add 0 (r 28) 336,
   .moveWide .W64 .MOVZ (r 2) 2264 0,
   .addSubShift .W64 .ADD (r 2) (r 28) (r 2) .LSL 0,
   .bl (-16040),
   .cbz .W64 true (r 0) 288,
   .moveWide .W64 .MOVZ (r 0) 2264 0,
   .addSubShift .W64 .ADD (r 0) (r 28) (r 0) .LSL 0,
   mov 1 22,
   .moveWide .W64 .MOVZ (r 2) 32 0,
   .bl (-17024),
   .cbz .W64 false (r 0) 264,
   .moveWide .W64 .MOVZ (r 20) 2296 0,
   .addSubShift .W64 .ADD (r 20) (r 28) (r 20) .LSL 0,
   .moveWide .W64 .MOVZ (r 23) 1 0,
   .b 24,
   mov 0 28,
   mov 1 22,
   .bl (-9248),
   .cbz .W64 false (r 0) 232,
   add 20 (r 0) 32,
   mov 0 20,
   add 1 (r 19) 72,
   add 2 (r 28) 136,
   add 3 (r 21) 72,
   .moveWide .W64 .MOVZ (r 4) 11016 0,
   .addSubShift .W64 .ADD (r 4) (r 28) (r 4) .LSL 0,
   .bl (-12276),
   .cbz .W64 true (r 0) 196,
   .moveWide .W64 .MOVZ (r 9) 11016 0,
   .addSubShift .W64 .ADD (r 9) (r 28) (r 9) .LSL 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 9) 0),
   .addSubImm .W64 .SUBS .xzr (r 9) 1 false,
   .bCond .NE 176,
   .moveWide .W64 .MOVZ (r 0) 11024 0,
   .addSubShift .W64 .ADD (r 0) (r 28) (r 0) .LSL 0,
   mov 1 22,
   .moveWide .W64 .MOVZ (r 2) 32 0,
   .bl (-17232),
   add 1 (r 21) 72,
   .moveWide .W64 .MOVZ (r 2) 32 0,
   .bl (-17244),
   add 0 (r 21) 0,
   add 1 (r 28) 296,
   add 2 (r 19) 72,
   .moveWide .W64 .MOVZ (r 3) 11024 0,
   .addSubShift .W64 .ADD (r 3) (r 28) (r 3) .LSL 0,
   .moveWide .W64 .MOVZ (r 4) 13064 0,
   .addSubShift .W64 .ADD (r 4) (r 28) (r 4) .LSL 0,
   .bl (-12924),
   .cbz .W64 true (r 0) 108,
   add 0 (r 28) 136,
   .moveWide .W64 .MOVZ (r 1) 13064 0,
   .addSubShift .W64 .ADD (r 1) (r 28) (r 1) .LSL 0,
   .moveWide .W64 .MOVZ (r 2) 8080 0,
   .addSubShift .W64 .ADD (r 2) (r 28) (r 2) .LSL 0,
   .moveWide .W64 .MOVZ (r 3) 5472 0,
   .addSubShift .W64 .ADD (r 3) (r 28) (r 3) .LSL 0,
   .bl (-13872),
   .cbz .W64 true (r 0) 72,
   mov 0 28,
   mov 1 22,
   add 2 (r 28) 32,
   .moveWide .W64 .MOVZ (r 3) 13080 0,
   .addSubShift .W64 .ADD (r 3) (r 28) (r 3) .LSL 0,
   .moveWide .W64 .MOVZ (r 4) 13064 0,
   .addSubShift .W64 .ADD (r 4) (r 28) (r 4) .LSL 0,
   .bl (-10388),
   .str .X64 .xzr (.Offset (r 19) 64),
   .cbz .W64 false (r 23) 24,
   mov 0 28,
   .moveWide .W64 .MOVZ (r 1) 2264 0,
   .addSubShift .W64 .ADD (r 1) (r 28) (r 1) .LSL 0,
   add 2 (r 28) 336,
   .bl (-8608),
   mov 0 28,
   .bl (-4408),
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80),
   .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48),
   .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16),
   .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 106
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | challenge_find | enr_decode | equal | node_find | id_verify | copy | derive_keys | message_decrypt | session_put | node_add | handle_message
  deriving DecidableEq

/-- Distances from the linked entry to each called symbol. -/
def childOffset : Child → Address
  | .challenge_find => 9792
  | .enr_decode => 15936
  | .equal => 16896
  | .node_find => 9088
  | .id_verify => 12080
  | .copy => 16992
  | .derive_keys => 12640
  | .message_decrypt => 13552
  | .session_put => 10032
  | .node_add => 8224
  | .handle_message => 4016

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 13 => some .challenge_find
  | 26 => some .enr_decode
  | 32 => some .equal
  | 40 => some .node_find
  | 49 => some .id_verify
  | 60 => some .copy
  | 63 => some .copy
  | 71 => some .derive_keys
  | 80 => some .message_decrypt
  | 89 => some .session_put
  | 96 => some .node_add
  | 98 => some .handle_message
  | _ => none

end Discv5.OnHandshake.ARM64
