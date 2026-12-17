import Models.Discv5OnNodesImage
import Models.Discv5BucketARM64

namespace Discv5.OnNodes.ARM64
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
   .bCond .NE (404),
   .moveWide .W64 .MOVZ (r 1) 1 0,
   .bl (-2720),
   mov 1 0,
   mov 0 28,
   .bl (-2652),
   .cbz .W64 false (r 1) (380),
   mov 25 0,
   mov 0 28,
   .moveWide .W64 .MOVZ (r 1) 2 0,
   .bl (-2752),
   .cbz .W64 false (r 0) (360),
   mov 24 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 24) 0),
   .addSubImm .W64 .SUBS .xzr (r 9) 2 false,
   .bCond .NE (344),
   add 0 (r 28) 64,
   .moveWide .W64 .MOVZ (r 1) 8 0,
   .bl (-15376),
   mov 2 0,
   mov 0 28,
   add 1 (r 28) 176,
   .moveWide .W64 .MOVZ (r 3) 3 0,
   .bl (-7988),
   .cbz .W64 false (r 0) (308),
   mov 19 0,
   .moveWide .W64 .MOVZ (r 23) 0 0,
   .ldr .W32 .B8 false (r 9) (.Offset (r 19) 126),
   .addSubImm .W32 .SUBS .xzr (r 9) 1 false,
   .bCond .NE (56),
   .ldr .W32 .B8 false (r 9) (.Offset (r 19) 127),
   .moveWide .W64 .MOVZ (r 10) 1848 0,
   .dataProc3 .W64 .MADD (r 9) (r 9) (r 10) .xzr,
   .ldr .W64 .X64 false (r 10) (.Offset (r 28) 8),
   .moveWide .W64 .MOVZ (r 11) 41392 0,
   .moveWide .W64 .MOVK (r 11) 3 16,
   .moveWide .W64 .MOVK (r 11) 0 32,
   .moveWide .W64 .MOVK (r 11) 0 48,
   .addSubShift .W64 .ADD (r 10) (r 10) (r 11) .LSL 0,
   .addSubShift .W64 .ADD (r 23) (r 10) (r 9) .LSL 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 23) 32),
   .addSubImm .W64 .SUBS .xzr (r 9) 0 false,
   .condSelect .W64 .CSEL (r 23) (r 23) .xzr .NE,
   .moveWide .W64 .MOVZ (r 22) 23776 0,
   .addSubShift .W64 .ADD (r 22) (r 28) (r 22) .LSL 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 22) 8),
   .addSubShift .W64 .ADD (r 22) (r 22) (r 9) .LSL 0,
   .addSubShift .W64 .SUB (r 20) (r 24) (r 22) .LSL 0,
   .bitfield .W64 .UBFM (r 20) (r 20) 5 63,
   .ldr .W64 .X64 false (r 21) (.Offset (r 24) 24),
   .addSubShift .W64 .ADD (r 21) (r 20) (r 21) .LSL 0,
   add 20 (r 20) 1,
   .addSubShift .W64 .SUBS .xzr (r 20) (r 21) .LSL 0,
   .bCond .CS (104),
   .addSubShift .W64 .ADD (r 24) (r 22) (r 20) .LSL 5,
   .ldr .W64 .X64 false (r 9) (.Offset (r 24) 24),
   .addSubShift .W64 .ADD (r 20) (r 20) (r 9) .LSL 0,
   mov 0 28,
   mov 1 24,
   mov 2 19,
   mov 3 23,
   .moveWide .W64 .MOVZ (r 4) 0 0,
   .moveWide .W64 .MOVZ (r 5) 0 0,
   .moveWide .W64 .MOVZ (r 6) 0 0,
   .moveWide .W64 .MOVZ (r 7) 0 0,
   .moveWide .W64 .MOVZ (r 8) 0 0,
   .moveWide .W64 .MOVZ (r 9) 0 0,
   .moveWide .W64 .MOVZ (r 10) 0 0,
   .moveWide .W64 .MOVZ (r 11) 0 0,
   .moveWide .W64 .MOVZ (r 12) 0 0,
   .moveWide .W64 .MOVZ (r 13) 0 0,
   .moveWide .W64 .MOVZ (r 14) 0 0,
   .moveWide .W64 .MOVZ (r 15) 0 0,
   .moveWide .W64 .MOVZ (r 16) 0 0,
   .moveWide .W64 .MOVZ (r 17) 0 0,
   .moveWide .W64 .MOVZ (r 26) 0 0,
   .moveWide .W64 .MOVZ (r 27) 0 0,
   .bl (-828),
   .b (-104),
   .ldr .W32 .B8 false (r 9) (.Offset (r 19) 138),
   .cbz .W32 true (r 9) (32),
   .moveWide .W64 .MOVZ (r 9) 5 0,
   .addSubShift .W64 .SUBS .xzr (r 25) (r 9) .LSL 0,
   .condSelect .W64 .CSEL (r 9) (r 25) (r 9) .CC,
   .moveWide .W64 .MOVZ (r 10) 1 0,
   .addSubImm .W64 .SUBS .xzr (r 9) 0 false,
   .condSelect .W64 .CSEL (r 9) (r 9) (r 10) .NE,
   .str .B8 (r 9) (.Offset (r 19) 138),
   .ldr .W32 .B8 false (r 10) (.Offset (r 19) 137),
   .addSubImm .W32 .ADD (r 10) (r 10) 1 false,
   .str .B8 (r 10) (.Offset (r 19) 137),
   .addSubShift .W32 .SUBS .xzr (r 10) (r 9) .LSL 0,
   .bCond .CC (24),
   mov 0 28,
   mov 1 19,
   .moveWide .W64 .MOVZ (r 2) 1 0,
   .bl (-4632),
   .b (16),
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 24),
   add 9 (r 9) 1000,
   .str .X64 (r 9) (.Offset (r 19) 128),
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80),
   .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48),
   .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16),
   .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 118
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | msg_field | item_uint | load_be | request_match | nodes_record | request_end
  deriving DecidableEq

def childOffset : Child → Address
  | .msg_field => 2672
  | .item_uint => 2592
  | .load_be => 15264
  | .request_match => 7856
  | .nodes_record => 480
  | .request_end => 4208

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 12 => some .msg_field
  | 15 => some .item_uint
  | 20 => some .msg_field
  | 28 => some .load_be
  | 33 => some .request_match
  | 87 => some .nodes_record
  | 106 => some .request_end
  | _ => none

end Discv5.OnNodes.ARM64
