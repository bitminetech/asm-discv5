import Models.Discv5OnPongImage
import Models.Discv5BucketARM64

namespace Discv5.OnPong.ARM64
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
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 72),
   .addSubImm .W64 .SUBS .xzr (r 9) 8 false,
   .bCond .NE (328),
   .moveWide .W64 .MOVZ (r 1) 1 0,
   .bl (-1008),
   mov 1 0,
   mov 0 28,
   .bl (-940),
   .cbz .W64 false (r 1) (304),
   mov 20 0,
   add 0 (r 28) 64,
   .moveWide .W64 .MOVZ (r 1) 8 0,
   .bl (-13632),
   mov 2 0,
   mov 0 28,
   add 1 (r 28) 176,
   .moveWide .W64 .MOVZ (r 3) 1 0,
   .bl (-6244),
   .cbz .W64 false (r 0) (264),
   mov 19 0,
   mov 0 28,
   .moveWide .W64 .MOVZ (r 1) 2 0,
   .bl (-1080),
   .cbz .W64 false (r 0) (172),
   mov 23 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 23) 0),
   .addSubImm .W64 .SUBS .xzr (r 9) 1 false,
   .bCond .NE (156),
   .ldr .W64 .X64 false (r 24) (.Offset (r 23) 16),
   .addSubImm .W64 .SUBS .xzr (r 24) 4 false,
   .bCond .EQ (12),
   .addSubImm .W64 .SUBS .xzr (r 24) 16 false,
   .bCond .NE (136),
   mov 0 28,
   .moveWide .W64 .MOVZ (r 1) 3 0,
   .bl (-1132),
   mov 1 0,
   mov 0 28,
   .bl (-1064),
   .cbz .W64 false (r 1) (108),
   mov 25 0,
   .addSubImm .W64 .SUBS .xzr (r 25) 16 true,
   .bCond .CS (96),
   mov 0 28,
   .moveWide .W64 .MOVZ (r 1) 4 0,
   .moveWide .W64 .MOVZ (r 2) 80 0,
   .bl (-7608),
   .cbz .W64 false (r 0) (76),
   mov 22 0,
   .str .X64 (r 25) (.Offset (r 22) 16),
   .moveWide .W64 .MOVZ (r 9) 4 0,
   .moveWide .W64 .MOVZ (r 10) 6 0,
   .addSubImm .W64 .SUBS .xzr (r 24) 4 false,
   .condSelect .W64 .CSEL (r 9) (r 9) (r 10) .EQ,
   .str .X64 (r 9) (.Offset (r 22) 24),
   add 0 (r 22) 32,
   .ldr .W64 .X64 false (r 1) (.Offset (r 23) 8),
   .moveWide .W64 .MOVZ (r 17) 9408 0,
   .addSubShift .W64 .ADD (r 1) (r 1) (r 17) .LSL 0,
   .addSubShift .W64 .ADD (r 1) (r 1) (r 28) .LSL 0,
   mov 2 24,
   .bl (-14036),
   add 0 (r 22) 48,
   add 1 (r 28) 176,
   .moveWide .W64 .MOVZ (r 2) 32 0,
   .bl (-14052),
   mov 0 28,
   mov 1 19,
   .moveWide .W64 .MOVZ (r 2) 1 0,
   .bl (-2804),
   mov 0 28,
   mov 1 19,
   .bl (-6176),
   .cbz .W64 false (r 0) (44),
   mov 21 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 21) 112),
   .addSubShift .W64 .SUBS .xzr (r 20) (r 9) .LSL 0,
   .bCond .LS (28),
   mov 0 28,
   mov 1 21,
   .moveWide .W64 .MOVZ (r 2) 771 0,
   .moveWide .W64 .MOVZ (r 3) 1 0,
   .moveWide .W64 .MOVZ (r 4) 0 0,
   .bl (-3148),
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
  | msg_field | item_uint | load_be | request_match | action | copy | request_end | node_find | request_start
  deriving DecidableEq

def childOffset : Child → Address
  | .msg_field => 960
  | .item_uint => 880
  | .load_be => 13552
  | .request_match => 6144
  | .action => 7392
  | .copy => 13760
  | .request_end => 2496
  | .node_find => 5856
  | .request_start => 2784

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 12 => some .msg_field
  | 15 => some .item_uint
  | 20 => some .load_be
  | 25 => some .request_match
  | 30 => some .msg_field
  | 43 => some .msg_field
  | 46 => some .item_uint
  | 54 => some .action
  | 69 => some .copy
  | 73 => some .copy
  | 77 => some .request_end
  | 80 => some .node_find
  | 91 => some .request_start
  | _ => none

end Discv5.OnPong.ARM64
