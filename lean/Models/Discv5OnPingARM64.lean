import Models.Discv5OnPingImage
import Models.Discv5BucketARM64

namespace Discv5.OnPing.ARM64
open Arm64 Discv5.Baseline

private abbrev r : BitVec 5 → Reg := .gpr
private abbrev mov (dst src : BitVec 5) : Instr := .logicalShift .W64 .ORR (r dst) .xzr (r src) .LSL 0
private abbrev add (dst : BitVec 5) (src : Reg) (offset : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD (r dst) src offset false

def instructions : List Instr :=
  [.stp .W64 (r 29) .lr (.PreIndex .sp (-96)), add 29 .sp 0,
   .stp .W64 (r 19) (r 20) (.Offset .sp 16), .stp .W64 (r 21) (r 22) (.Offset .sp 32),
   .stp .W64 (r 23) (r 24) (.Offset .sp 48), .stp .W64 (r 25) (r 26) (.Offset .sp 64),
   .stp .W64 (r 27) (r 28) (.Offset .sp 80),
   mov 28 0, .moveWide .W64 .MOVZ (r 1) 1 0, .bl (-740),
   mov 1 0, mov 0 28, .bl (-672), .cbz .W64 false .x1 80,
   add 20 (r 28) 32, mov 0 28, .bl (-144),
   .ldr .W64 .X64 false (r 9) (.Offset (r 28) 8),
   .ldr .W64 .X64 false (r 1) (.Offset (r 9) 104), .bl (-13100),
   add 1 (r 20) 16, .ldr .W64 .X64 false (r 9) (.Offset (r 20) 8),
   .moveWide .W64 .MOVZ (r 2) 4 0, .moveWide .W64 .MOVZ (r 10) 16 0,
   .addSubImm .W64 .SUBS .xzr (r 9) 4 false,
   .condSelect .W64 .CSEL .x2 .x2 (r 10) .EQ, .bl (-13256),
   .ldr .W64 .X64 false (r 1) (.Offset (r 20) 0), .bl (-13136),
   mov 2 0, mov 0 28, .moveWide .W64 .MOVZ (r 1) 2 0, .bl (-288),
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80), .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48), .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16), .ldp .W64 false (r 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 40
def sitePC (base : Address) (i : Site) : Address := base+BitVec.ofNat 64 (4*i.val)
def program (base : Address) : Program := Program.ofWords base Image.arm64
def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = Image.arm64[i.val]!

inductive Child where
  | field | uint | identifier | scalar | bytes | reply
  deriving DecidableEq

def childOffset : Child → Address
  | .field => 704
  | .uint => 624
  | .identifier => 80
  | .scalar => 13024
  | .bytes => 13152
  | .reply => 160

def childPC (base : Address) (child : Child) : Address := base-childOffset child

def childAt (i : Site) : Option Child :=
  match i.val with
  | 9 => some .field
  | 12 => some .uint
  | 16 => some .identifier
  | 19 => some .scalar
  | 26 => some .bytes
  | 28 => some .scalar
  | 32 => some .reply
  | _ => none

end Discv5.OnPing.ARM64
