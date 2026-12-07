import Models.Discv5WakeupImage
import Models.Discv5ActionARM64
import Models.Discv5BucketARM64
import Reference.Discv5Wakeup

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC)
open Discv5.Bucket.ARM64 (Access)

abbrev Site := Fin 41
private abbrev g : BitVec 5 → Reg := .gpr
private abbrev mov (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0
private abbrev compare (a b : Reg) : Instr := .addSubShift .W64 .SUBS .xzr a b .LSL 0
private abbrev selectDeadline : Instr := .condSelect .W64 .CSEL (g 20) (g 9) (g 20) .CC

def instructions : List Instr :=
  [.stp .W64 (g 29) .lr (.PreIndex .sp (-96)), .addSubImm .W64 .ADD (g 29) .sp 0 false,
   .stp .W64 (g 19) (g 20) (.Offset .sp 16), .stp .W64 (g 21) (g 22) (.Offset .sp 32),
   .stp .W64 (g 23) (g 24) (.Offset .sp 48), .stp .W64 (g 25) (g 26) (.Offset .sp 64),
   .stp .W64 (g 27) (g 28) (.Offset .sp 80), mov (g 28) .x0,
   .ldr .W64 .X64 false (g 19) (.Offset (g 28) 8),
   .ldr .W64 .X64 false (g 20) (.Offset (g 19) 160),
   .ldr .W64 .X64 false (g 9) (.Offset (g 19) 168),
   .cbz .W64 false (g 9) 12, compare (g 9) (g 20), selectDeadline,
   .moveWide .W64 .MOVZ (g 9) 36528 0, .moveWide .W64 .MOVK (g 9) 3 16,
   .moveWide .W64 .MOVK (g 9) 0 32, .moveWide .W64 .MOVK (g 9) 0 48,
   .addSubShift .W64 .ADD (g 10) (g 19) (g 9) .LSL 0,
   .moveWide .W64 .MOVZ (g 11) 32 0,
   .ldr .W32 .B8 false (g 9) (.Offset (g 10) 124), .cbz .W32 false (g 9) 16,
   .ldr .W64 .X64 false (g 9) (.Offset (g 10) 128), compare (g 9) (g 20),
   selectDeadline, .addSubImm .W64 .ADD (g 10) (g 10) 152 false,
   .addSubImm .W64 .SUBS (g 11) (g 11) 1 false, .bCond .NE (-28),
   mov .x0 (g 28), .moveWide .W64 .MOVZ .x1 6 0, .moveWide .W64 .MOVZ .x2 24 0,
   .bl (-12316), .cbz .W64 false .x0 8, .str .X64 (g 20) (.Offset .x0 16),
   .ldp .W64 false (g 27) (g 28) (.Offset .sp 80), .ldp .W64 false (g 25) (g 26) (.Offset .sp 64),
   .ldp .W64 false (g 23) (g 24) (.Offset .sp 48), .ldp .W64 false (g 21) (g 22) (.Offset .sp 32),
   .ldp .W64 false (g 19) (g 20) (.Offset .sp 16),
   .ldp .W64 false (g 29) .lr (.PostIndex .sp 96), .ret .lr]

def program (base : Address) : Program := Program.ofWords base arm64Words
def actionPC (base : Address) : Address := base - 12192
def actionResume (base : Address) : Address := sitePC base 32

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ i : Site, (sitePC base i).toNat % 4 = 0 ∧ memory.canExec (sitePC base i) 4 = true ∧
    memory.read32 (sitePC base i) = arm64Words[i.val]!

def observe (s : State) (i : Instr) : Access :=
  match i with
  | .ldr .W32 .B8 false _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 1), none⟩
  | .str width _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, width.bytes)⟩
  | _ => Discv5.Bucket.ARM64.observe s i

end Discv5.Wakeup.ARM64
