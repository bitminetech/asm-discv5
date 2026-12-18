import Models.Discv5HandleMessageImage
import Models.Discv5BucketARM64

namespace Discv5.HandleMessage.ARM64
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
   .moveWide .W64 .MOVZ (r 19) 5472 0,
   .addSubShift .W64 .ADD (r 19) (r 28) (r 19) .LSL 0,
   .ldr .W64 .X64 false (r 20) (.Offset (r 19) 16),
   .addSubImm .W64 .SUBS .xzr (r 20) 2 false,
   .bCond .CC (280),
   .ldr .W64 .X64 false (r 9) (.Offset (r 19) 8),
   .addSubShift .W64 .ADD (r 19) (r 19) (r 9) .LSL 0,
   .ldr .W32 .B8 false (r 22) (.Offset (r 19) 0),
   .moveWide .W64 .MOVZ (r 21) 9384 0,
   .addSubShift .W64 .ADD (r 21) (r 28) (r 21) .LSL 0,
   .addSubImm .W64 .SUB (r 9) (r 20) 1 false,
   .str .X64 (r 9) (.Offset (r 21) 16),
   .moveWide .W64 .MOVZ (r 17) 1304 0,
   .str .X64 (r 17) (.Offset (r 21) 0),
   .moveWide .W64 .MOVZ (r 17) 24 0,
   .str .X64 (r 17) (.Offset (r 21) 8),
   .addSubImm .W64 .ADD (r 0) (r 21) 24 false,
   .addSubImm .W64 .ADD (r 1) (r 19) 1 false,
   .addSubImm .W64 .SUB (r 2) (r 20) 1 false,
   .bl (-13084),
   .moveWide .W64 .MOVZ (r 1) 23776 0,
   .addSubShift .W64 .ADD (r 1) (r 28) (r 1) .LSL 0,
   .moveWide .W64 .MOVZ (r 9) 40984 0,
   .str .X64 (r 9) (.Offset (r 1) 0),
   mov 0 21,
   .bl (0),
   .cbz .W64 true (r 0) (192),
   .moveWide .W64 .MOVZ (r 9) 23776 0,
   .addSubShift .W64 .ADD (r 9) (r 28) (r 9) .LSL 0,
   .ldr .W64 .X64 false (r 10) (.Offset (r 9) 8),
   .addSubShift .W64 .ADD (r 9) (r 9) (r 10) .LSL 0,
   .ldr .W64 .X64 false (r 10) (.Offset (r 9) 0),
   .addSubImm .W64 .SUBS .xzr (r 10) 2 false,
   .bCond .NE (164),
   mov 0 28,
   .moveWide .W64 .MOVZ (r 1) 0 0,
   .bl (-352),
   .cbz .W64 false (r 0) (148),
   mov 23 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 23) 0),
   .addSubImm .W64 .SUBS .xzr (r 9) 1 false,
   .bCond .NE (132),
   .ldr .W64 .X64 false (r 20) (.Offset (r 23) 16),
   .addSubImm .W64 .SUBS .xzr (r 20) 8 false,
   .bCond .HI (120),
   .str .X64 (r 20) (.Offset (r 28) 72),
   .str .X64 .xzr (.Offset (r 28) 64),
   .addSubImm .W64 .ADD (r 0) (r 28) 64 false,
   .ldr .W64 .X64 false (r 1) (.Offset (r 23) 8),
   .moveWide .W64 .MOVZ (r 17) 9408 0,
   .addSubShift .W64 .ADD (r 1) (r 1) (r 17) .LSL 0,
   .addSubShift .W64 .ADD (r 1) (r 1) (r 28) .LSL 0,
   mov 2 20,
   .bl (-13220),
   mov 0 28,
   .addSubImm .W32 .SUBS .xzr (r 22) 1 false,
   .bCond .NE (12),
   .bl (268),
   .b (64),
   .addSubImm .W32 .SUBS .xzr (r 22) 2 false,
   .bCond .NE (12),
   .bl (508),
   .b (48),
   .addSubImm .W32 .SUBS .xzr (r 22) 3 false,
   .bCond .NE (12),
   .bl (1292),
   .b (32),
   .addSubImm .W32 .SUBS .xzr (r 22) 4 false,
   .bCond .NE (12),
   .bl (2188),
   .b (16),
   .addSubImm .W32 .SUBS .xzr (r 22) 5 false,
   .bCond .NE (8),
   .bl (364),
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80),
   .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48),
   .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16),
   .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 89
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ (if i.val = 33 then ∃ d, decode (m.read32 pc) = some (.bl d)
     else m.read32 pc = Image.arm64[i.val]!)

inductive Child where
  | copy | rlp_decode | msg_field | on_ping | on_pong | on_findnode | on_nodes | on_talkreq
  deriving DecidableEq

/-- Relative to the caller image before applying the external decoder relocation. -/
def childOffset : Child → Address
  | .copy => 12976
  | .rlp_decode => -132
  | .msg_field => 176
  | .on_ping => -528
  | .on_pong => -784
  | .on_findnode => -1584
  | .on_nodes => -2496
  | .on_talkreq => -688

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 27 => some .copy
  | 33 => some .rlp_decode
  | 44 => some .msg_field
  | 61 => some .copy
  | 65 => some .on_ping
  | 69 => some .on_pong
  | 73 => some .on_findnode
  | 77 => some .on_nodes
  | 81 => some .on_talkreq
  | _ => none

end Discv5.HandleMessage.ARM64
