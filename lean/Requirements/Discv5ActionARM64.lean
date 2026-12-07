import Models.Discv5ActionARM64
import Requirements.Discv5ZeroARM64

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline

inductive Transcript where
  | rejected (body : List Access)
  | appended (before : List Access) (zero : List Discv5.Zero.ARM64.Observation) (after : List Access)

def Transcript.body : Transcript → List Access
  | .rejected body => body
  | .appended before _ after => before ++ after

def Transcript.child : Transcript → List Discv5.Zero.ARM64.Observation
  | .rejected _ => []
  | .appended _ events _ => events

def Transcript.length (trace : Transcript) : Nat := trace.body.length + trace.child.length

inductive Completed (s : State) : State → Transcript → Prop where
  | rejected {t : State} {body : List Access} :
      Replay s.pc (continuation s) s body t → t.pc = continuation s → Completed s t (.rejected body)
  | appended {u v t : State} {before after : List Access} {zero : List Discv5.Zero.ARM64.Observation} :
      Replay s.pc (continuation s) s before u → u.pc = childBase s.pc → u.readReg64 .lr = resumePC s.pc →
      Discv5.Zero.ARM64.Completed u v zero → Replay s.pc (continuation s) v after t → t.pc = continuation s →
      Completed s t (.appended before zero after)

def SamePublic (s t : State) : Prop := s.pc = t.pc ∧ s.sp = t.sp ∧ continuation s = continuation t ∧
  scratchField s = scratchField t ∧ buffer s = buffer t ∧ capacity s = capacity t ∧ used s = used t ∧ size s = size t

def Protected (s : State) (a : Address) : Prop :=
  (callerCode s).Contains a ∨ (calleeCode s).Contains a ∨ (frame s).Contains a ∨
    (scratchLoan s).Contains a ∨ (loan s).Contains a

def Reborrowed (s t : State) : Prop := ∀ addr, Protected s addr → s.mem.cells addr = t.mem.cells addr

def WrittenByAppend (s : State) (addr : Address) : Prop :=
  (Region.mk (countField s) 8).Contains addr ∨ (Region.mk (output s) (size s)).Contains addr

def Result (s t : State) : Prop :=
  match reference (capacity s) (used s) (size s) (kind s) with
  | none => t.readReg64 .x0 = 0 ∧ ∀ addr, ¬ (frame s).Contains addr → t.mem.cells addr = s.mem.cells addr
  | some action => t.readReg64 .x0 = output s ∧ t.mem.read64 (countField s) = BitVec.ofNat 64 action.usedAfter ∧
      (∀ i < action.length, t.mem.read8 (output s + BitVec.ofNat 64 i) = action.byte i) ∧
      ∀ addr, ¬ (frame s).Contains addr → ¬ WrittenByAppend s addr → t.mem.cells addr = s.mem.cells addr

def BodyGranted (s : State) (event : Access) : Prop :=
  s.mem.canExec event.pc 4 = true ∧ ContainsSpan (callerCode s) event.pc 4 ∧
  (∀ a w, event.read = some (a, w) →
    ContainsSpan (scratchLoan s) a w ∨ ContainsSpan (loan s) a w ∨ ContainsSpan (frame s) a w) ∧
  (∀ a w, event.write = some (a, w) → s.mem.canWrite a w = true ∧
    (ContainsSpan (loan s) a w ∨ ContainsSpan (frame s) a w))

def ChildGranted (s : State) (event : Discv5.Zero.ARM64.Observation) : Prop :=
  s.mem.canExec event.pc 4 = true ∧ ContainsSpan (calleeCode s) event.pc 4 ∧
    ∀ a w, event.write = some (a, w) → s.mem.canWrite a w = true ∧ ContainsSpan (loan s) a w

def PublicCost (body : Access → Nat) (callee : Discv5.Zero.ARM64.Observation → Nat) (trace : Transcript) : Nat :=
  (trace.body.map body).sum + (trace.child.map callee).sum

def Footprint (s : State) (trace : Transcript) (p : Address) : Prop :=
  (∃ event ∈ trace.body, (∃ i < 4, p = event.pc + BitVec.ofNat 64 i) ∨
    ∃ a w, (event.read = some (a, w) ∨ event.write = some (a, w)) ∧ ∃ i < w, p = a + BitVec.ofNat 64 i) ∨
  (∃ event ∈ trace.child, (∃ i < 4, p = event.pc + BitVec.ofNat 64 i) ∨
    ∃ a w, event.write = some (a, w) ∧ ∃ i < w, p = a + BitVec.ofNat 64 i) ∨ p = continuation s

/-- Only the allocation, addresses, size and existing byte count determine
control or addresses. Kind is disclosed in the returned action. Any physical
timing claim assumes ordinary RAM and the admitted instructions realize the
public cost model under the deployment's scheduling and cache conditions. -/
def requirements : Discv5.Baseline.Requirements where
  image := arm64Image words
  reference := ∀ actual s t trace, Entry actual s → Completed s t trace → Result s t
  abi := ∀ actual s t trace, Entry actual s → Completed s t trace → t.pc = continuation s ∧
    t.status = .Running ∧ t.sp = s.sp ∧
    (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 →
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r))
  memorySafety := ∀ actual s t trace, Entry actual s → Completed s t trace →
    (∀ event ∈ trace.body, BodyGranted s event) ∧ (∀ event ∈ trace.child, ChildGranted s event) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)
  termination := ∀ actual s, Entry actual s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 39 + 4 * size s ∧
    ∀ u observations, Completed s u observations → u = t ∧ observations = trace
  concurrency :=
    (∀ actual s t trace, Entry actual s → Completed s t trace →
      ∀ a, Footprint s trace a → Protected s a ∨ a = continuation s) ∧
    ∀ actual s u t trace, Entry actual s → Entry actual u → SamePublic s u → Reborrowed s u →
      kind s = kind u → Completed s t trace → ∃ v, Completed u v trace ∧ Result u v
  publicTrace := ∀ actual s u t v trace other, Entry actual s → Entry actual u → SamePublic s u →
    Completed s t trace → Completed u v other → trace = other
  disclosure := ∀ actual s u t v trace other, Entry actual s → Entry actual u → SamePublic s u →
    Completed s t trace → Completed u v other → trace = other ∧ t.readReg64 .x0 = v.readReg64 .x0
  timing := ∀ body callee actual s u t v trace other, Entry actual s → Entry actual u → SamePublic s u →
    Completed s t trace → Completed u v other → PublicCost body callee trace = PublicCost body callee other
  effects := ∀ actual s t trace, Entry actual s → Completed s t trace →
    t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab

end Discv5.Action.ARM64
