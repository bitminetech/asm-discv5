import Models.Discv5CopyARM64
import Models.Discv5BucketARM64
import Reference.Discv5LocalRecord

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Reference.ResultRecord (localLengthOffset localRecordOffset)
open Discv5.Bucket.ARM64 (Access)

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb,
   0xaa0003f3, 0xaa0103f4, 0xd2800020, 0xf9405e75, 0xf9400289, 0xf1006129, 0x54000163, 0xeb15013f,
   0x54000123, 0xd2800309, 0xf9000689, 0xf9000a95, 0x91006280, 0x91030261, 0xaa1503e2,
   0x97fffd52, 0xd2800000, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

private abbrev g : BitVec 5 → Reg := .gpr
private abbrev mov (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def instructions : List Instr :=
  [.stp .W64 (g 29) .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD (g 29) .sp 0 false,
   .stp .W64 (g 19) (g 20) (.Offset .sp 16), .stp .W64 (g 21) (g 22) (.Offset .sp 32),
   .stp .W64 (g 23) (g 24) (.Offset .sp 48), .stp .W64 (g 25) (g 26) (.Offset .sp 64),
   .stp .W64 (g 27) (g 28) (.Offset .sp 80),
   mov (g 19) .x0, mov (g 20) .x1, .moveWide .W64 .MOVZ .x0 1 0,
   .ldr .W64 .X64 false (g 21) (.Offset (g 19) 184), .ldr .W64 .X64 false (g 9) (.Offset (g 20) 0),
   .addSubImm .W64 .SUBS (g 9) (g 9) 24 false, .bCond .CC 44,
   .addSubShift .W64 .SUBS .xzr (g 9) (g 21) .LSL 0, .bCond .CC 36,
   .moveWide .W64 .MOVZ (g 9) 24 0, .str .X64 (g 9) (.Offset (g 20) 8),
   .str .X64 (g 21) (.Offset (g 20) 16), .addSubImm .W64 .ADD .x0 (g 20) 24 false,
   .addSubImm .W64 .ADD .x1 (g 19) 192 false, mov .x2 (g 21), .bl (-2744),
   .moveWide .W64 .MOVZ .x0 0 0, .ldp .W64 false (g 27) (g 28) (.Offset .sp 80),
   .ldp .W64 false (g 25) (g 26) (.Offset .sp 64), .ldp .W64 false (g 23) (g 24) (.Offset .sp 48),
   .ldp .W64 false (g 21) (g 22) (.Offset .sp 32), .ldp .W64 false (g 19) (g 20) (.Offset .sp 16),
   .ldp .W64 false (g 29) .lr (.PostIndex .sp 96), .ret .lr]

abbrev Site := Fin 31

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 (4 * i.val)
def copyPC (base : Address) : Address := base - 2656#64
def program (base : Address) : Program := Program.ofWords base words

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]!

def observe (s : State) (i : Instr) : Access :=
  match i with
  | .ldr _ width _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, width.bytes), none⟩
  | .str width _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, width.bytes)⟩
  | _ => Discv5.Bucket.ARM64.observe s i

inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {trace : List Access} (i : Site)
      (running : s.status = .Running) (internal : s.pc ≠ stop) (pc : s.pc = sitePC base i)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (tail : Replay base stop ((program base).evalInst instructions[i.val]! s) trace t) :
      Replay base stop s (observe s instructions[i.val]! :: trace) t

end Discv5.LocalRecord.ARM64
