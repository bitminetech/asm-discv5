import Proofs.Discv5WakeupARM64AfterGrants

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)

def WrapperFootprint (trace : Transcript) (p : Address) : Prop :=
  ∃ e ∈ trace.body, (∃ i < 4, p = e.pc + BitVec.ofNat 64 i) ∨
    ∃ a w, (e.read = some (a,w) ∨ e.write = some (a,w)) ∧
      ∃ i < w, p = a + BitVec.ofNat 64 i

def Protected (s : State) (p : Address) : Prop :=
  (callerCode s).Contains p ∨ (stack s).Contains p ∨ (timerDescriptor s).Contains p ∨
    (timerState s).Contains p ∨ Discv5.Action.ARM64.Protected (actionBoundary s) p ∨
    p = continuation s

def PeerWrites (s : State) (writes : List Address) : Prop :=
  ∀ p ∈ writes, ¬ Protected s p

def Footprint (s : State) (trace : Transcript) (p : Address) : Prop :=
  WrapperFootprint trace p ∨ Discv5.Action.ARM64.Footprint (actionBoundary s) trace.action p ∨ p = continuation s

def FirstReturn (s : State) (trace : Transcript) : Prop :=
  (∀ e ∈ trace.body, e.pc ≠ continuation s) ∧
  (∀ e ∈ trace.action.body, e.pc ≠ continuation s) ∧
  (∀ e ∈ trace.action.child, e.pc ≠ continuation s)

def ABIPreserved (s t : State) : Prop :=
  t.status = .Running ∧ t.pc = continuation s ∧ t.sp = s.sp ∧ Nonvolatile s t

def Safe (s t : State) (trace : Transcript) : Prop :=
  (∀ e ∈ trace.body, Granted s e) ∧
  (∃ a b, ActionView a (actionBoundary s) ∧ Discv5.Action.ARM64.Completed a b trace.action ∧
    (∀ e ∈ trace.action.body, Discv5.Action.ARM64.BodyGranted a e) ∧
    (∀ e ∈ trace.action.child, Discv5.Action.ARM64.ChildGranted a e)) ∧
  (∀ addr, t.mem.perm addr = s.mem.perm addr)

structure PublishedRecord where
  count : Address
  header : Fin Action.actionHeader → BitVec 8
  deadline : Address

def recordObservation (s t : State) : Option PublishedRecord :=
  (expected s).map fun _ =>
    let boundary := actionBoundary s
    ⟨t.mem.read64 (Discv5.Action.ARM64.countField boundary),
      fun i => t.mem.read8 (Discv5.Action.ARM64.output boundary + BitVec.ofNat 64 i.val),
      t.mem.read64 (Discv5.Action.ARM64.output boundary + 16#64)⟩

def advertisedRecord (expected : Option Record) : Option PublishedRecord :=
  expected.map fun record =>
    ⟨BitVec.ofNat 64 record.reservation.usedAfter, fun i => record.reservation.byte i.val, record.wakeTime⟩

/-- Ordinary RAM leases, fixed public translation and memory timing, and no
interruption of the private frame delimit the architectural cost model.
Deadline data can affect the selected WAKEUP word, while only the public
presence of refresh and active requests affects instruction retirement. -/
def Cost (wrapper : Access → Nat) (action : Discv5.Action.ARM64.Transcript → Nat) (trace : Transcript) : Nat :=
  (trace.body.map wrapper).sum + action trace.action

def requirements : Requirements where
  image := arm64Image
  reference := ∀ actual s t trace, Entry actual s → Completed s t trace → Result s t
  abi := ∀ actual s t trace, Entry actual s → Completed s t trace → ABIPreserved s t
  memorySafety := ∀ actual s t trace, Entry actual s → Completed s t trace → Safe s t trace
  termination := ∀ actual s, Entry actual s →
    ∃ t trace, Completed s t trace ∧ trace.length ≤ 424 ∧ FirstReturn s trace ∧
      ∀ u events, Completed s u events → u = t ∧ events = trace
  concurrency := ∀ actual s t trace writes, Entry actual s → Completed s t trace → PeerWrites s writes →
    ∀ p, Footprint s trace p → p ∉ writes
  publicTrace := ∀ actual s u t v trace other, Entry actual s → Entry actual u → SamePublic s u →
    Completed s t trace → Completed u v other → trace = other
  disclosure := ∀ actual s u t v trace other, Entry actual s → Entry actual u → SamePublic s u →
    expected s = expected u → Completed s t trace → Completed u v other →
    trace = other ∧ recordObservation s t = recordObservation u v
  timing := ∀ wrapper action actual s u t v trace other, Entry actual s → Entry actual u → SamePublic s u →
    Completed s t trace → Completed u v other → Cost wrapper action trace = Cost wrapper action other
  effects := ∀ actual s t trace, Entry actual s → Completed s t trace →
    t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab

end Discv5.Wakeup.ARM64
