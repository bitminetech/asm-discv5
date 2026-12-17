import Models.Discv5OnFindNodeImage
import Models.Discv5BucketARM64

namespace Discv5.OnFindNode.ARM64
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
   .moveWide .W64 .MOVZ (r 1) 1 0,
   .bl (-1796),
   .cbz .W64 false (r 0) (364),
   mov 19 0,
   .ldr .W64 .X64 false (r 9) (.Offset (r 19) 0),
   .addSubImm .W64 .SUBS .xzr (r 9) 2 false,
   .bCond .NE (348),
   .moveWide .W64 .MOVZ (r 27) 23776 0,
   .addSubShift .W64 .ADD (r 27) (r 28) (r 27) .LSL 0,
   .ldr .W64 .X64 false (r 10) (.Offset (r 27) 8),
   .addSubShift .W64 .ADD (r 27) (r 27) (r 10) .LSL 0,
   .addSubShift .W64 .SUB (r 20) (r 19) (r 27) .LSL 0,
   .bitfield .W64 .UBFM (r 20) (r 20) 5 63,
   .ldr .W64 .X64 false (r 21) (.Offset (r 19) 24),
   .addSubShift .W64 .ADD (r 21) (r 20) (r 21) .LSL 0,
   add 20 (r 20) 1,
   .moveWide .W64 .MOVZ (r 22) 0 0,
   .addSubShift .W64 .SUBS .xzr (r 20) (r 21) .LSL 0,
   .bCond .CS (100),
   .addSubShift .W64 .ADD (r 1) (r 27) (r 20) .LSL 5,
   .ldr .W64 .X64 false (r 9) (.Offset (r 1) 24),
   .addSubShift .W64 .ADD (r 20) (r 20) (r 9) .LSL 0,
   mov 0 28,
   .bl (-1804),
   .cbz .W64 false (r 1) (276),
   mov 24 0,
   .addSubImm .W64 .SUBS .xzr (r 24) 256 false,
   .bCond .HI (-40),
   .addSubImm .W64 .SUBS .xzr (r 22) 16 false,
   .bCond .CS (-48),
   .moveWide .W64 .MOVZ (r 10) 13280 0,
   .addSubShift .W64 .ADD (r 10) (r 28) (r 10) .LSL 0,
   .moveWide .W64 .MOVZ (r 11) 0 0,
   .addSubShift .W64 .SUBS .xzr (r 11) (r 22) .LSL 0,
   .bCond .CS (24),
   .ldr .W64 .X64 false (r 12) (.RegOffset (r 10) (r 11) .UXTX 3),
   .addSubShift .W64 .SUBS .xzr (r 12) (r 24) .LSL 0,
   .bCond .EQ (-80),
   add 11 (r 11) 1,
   .b (-24),
   .str .X64 (r 24) (.RegOffset (r 10) (r 22) .UXTX 3),
   add 22 (r 22) 1,
   .b (-100),
   .moveWide .W64 .MOVZ (r 23) 0 0,
   .moveWide .W64 .MOVZ (r 27) 0 0,
   .addSubShift .W64 .SUBS .xzr (r 27) (r 22) .LSL 0,
   .bCond .CS (148),
   .addSubImm .W64 .SUBS .xzr (r 23) 16 false,
   .bCond .CS (140),
   .moveWide .W64 .MOVZ (r 9) 13280 0,
   .addSubShift .W64 .ADD (r 9) (r 28) (r 9) .LSL 0,
   .ldr .W64 .X64 false (r 24) (.RegOffset (r 9) (r 27) .UXTX 3),
   add 27 (r 27) 1,
   .cbz .W64 true (r 24) (24),
   .moveWide .W64 .MOVZ (r 9) 13408 0,
   .addSubShift .W64 .ADD (r 9) (r 28) (r 9) .LSL 0,
   .str .X64 .xzr (.RegOffset (r 9) (r 23) .UXTX 3),
   add 23 (r 23) 1,
   .b (-52),
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 8),
   add 25 (r 9) 2096,
   .moveWide .W64 .MOVZ (r 26) 442 0,
   .addSubImm .W64 .SUBS .xzr (r 23) 16 false,
   .bCond .CS (-72),
   .ldr .W32 .B8 false (r 9) (.Offset (r 25) 104),
   .addSubImm .W32 .SUBS .xzr (r 9) 1 false,
   .bCond .NE (52),
   .ldr .W32 .B8 false (r 9) (.Offset (r 25) 106),
   .cbz .W32 false (r 9) (44),
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 8),
   add 0 (r 9) 72,
   mov 1 25,
   .bl (-14736),
   .addSubShift .W64 .SUBS .xzr (r 0) (r 24) .LSL 0,
   .bCond .NE (20),
   .moveWide .W64 .MOVZ (r 9) 13408 0,
   .addSubShift .W64 .ADD (r 9) (r 28) (r 9) .LSL 0,
   .str .X64 (r 25) (.RegOffset (r 9) (r 23) .UXTX 3),
   add 23 (r 23) 1,
   add 25 (r 25) 448,
   .addSubImm .W64 .SUBS (r 26) (r 26) 1 false,
   .bCond .NE (-76),
   .b (-148),
   mov 0 28,
   mov 1 23,
   .moveWide .W64 .MOVZ (r 2) 0 0,
   .moveWide .W64 .MOVZ (r 3) 0 0,
   .bl (-572),
   mov 3 0,
   mov 0 28,
   mov 1 23,
   .moveWide .W64 .MOVZ (r 2) 1 0,
   .bl (-592),
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80),
   .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48),
   .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16),
   .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 108
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | msg_field | item_uint | log_distance | nodes_pack
  deriving DecidableEq

def childOffset : Child → Address
  | .msg_field => 1760
  | .item_uint => 1680
  | .log_distance => 14416
  | .nodes_pack => 192

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 9 => some .msg_field
  | 31 => some .item_uint
  | 80 => some .log_distance
  | 95 => some .nodes_pack
  | 100 => some .nodes_pack
  | _ => none

end Discv5.OnFindNode.ARM64
