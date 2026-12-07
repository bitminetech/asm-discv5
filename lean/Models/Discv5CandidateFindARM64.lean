import Models.Discv5BucketARM64
import Models.Discv5ByteEqualARM64
import Models.Discv5CandidateFindImage
import Reference.Discv5CandidateFind
import Proofs.Baseline

namespace Discv5.CandidateFind.ARM64

open Arm64 Discv5.Baseline

def instructions : List Instr :=
  [.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 20) .xzr .x1 .LSL 0,
   .moveWide .W64 .MOVZ (.gpr 21) 0 0,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 48),
   .addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 9) .LSL 0,
   .bCond .CS 52,
   .moveWide .W64 .MOVZ (.gpr 17) 112 0,
   .dataProc3 .W64 .MADD (.gpr 22) (.gpr 21) (.gpr 17) (.gpr 19),
   .addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 56 false,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 22) .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0,
   .moveWide .W64 .MOVZ .x2 32 0,
   .bl (-11532),
   .cbz .W64 true .x0 12,
   .addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false,
   .b (-48),
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 22) .LSL 0,
   .b 8,
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 33

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 (4 * i.val)
def target (base : Address) : Address := base - 11456#64
def resume (base : Address) : Address := base + 80#64

def program (base : Address) : Program := Program.ofWords base Image.arm64Words

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let p := sitePC base i
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = Image.arm64Words[i.val]!

def callerCode (s : State) : Region := ⟨s.pc, 132⟩
def calleeCode (s : State) : Region := ⟨target s.pc, 44⟩
def stack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def returnPC (s : State) : Address := s.readReg64 .lr
open Discv5.Reference.CandidateFind

def lookup (s : State) : Address := s.readReg64 .x0
def needle (s : State) : Address := s.readReg64 .x1
def countAddress (s : State) : Address := lookup s + 48#64
def count (s : State) : Nat := (s.mem.read64 (countAddress s)).toNat
def request (s : State) : Nat → BitVec 8 := fun i => s.mem.read8 (needle s + BitVec.ofNat 64 i)
def slotData (s : State) (index : Nat) : Nat → BitVec 8 :=
  fun i => s.mem.read8 (slotAddress (lookup s) index + BitVec.ofNat 64 i)

abbrev Access := Discv5.Bucket.ARM64.Access

def observe (s : State) (i : Instr) : Access :=
  match i with
  | .ldr .W32 .B8 false _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 1), none⟩
  | _ => Discv5.Bucket.ARM64.observe s i

inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Access} :
      s.status = .Running → s.pc ≠ stop →
      (program base).fetchMem s.mem s.pc = some i →
      Replay base stop ((program base).evalInst i s) trace t →
      Replay base stop s (observe s i :: trace) t

def needleLoan (s : State) : Region := ⟨needle s, 32⟩
def tableLoan (s : State) : Region := ⟨lookup s, lookupSize⟩

/-- The candidate count and ID array are borrowed from the lookup. The ID
arguments and table addressing metadata are network-public. The stack is
exclusive and disjoint from stable code and inputs. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (target s.pc) s.mem
  callerValid : (callerCode s).Valid
  calleeValid : (calleeCode s).Valid
  calleeBelow : 11456 ≤ s.pc.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  needleValid : (needleLoan s).Valid
  tableValid : (tableLoan s).Valid
  countLimit : count s ≤ capacity
  countRead : s.mem.canRead (countAddress s) 8 = true
  needleRead : Discv5.Model.ByteEqual.ARM64.readable s.mem (needle s) 32
  candidateRead : ∀ i < count s,
    Discv5.Model.ByteEqual.ARM64.readable s.mem (slotAddress (lookup s) i) 32
  stackCaller : (callerCode s).Disjoint (stack s)
  stackCallee : (calleeCode s).Disjoint (stack s)
  stackNeedle : (needleLoan s).Disjoint (stack s)
  stackTable : (tableLoan s).Disjoint (stack s)
  returnOutside : ¬(callerCode s).Contains (returnPC s) ∧ ¬(calleeCode s).Contains (returnPC s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true

end Discv5.CandidateFind.ARM64
