import Proofs.Discv5WakeupX86_64Grants

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline

def WrapperFootprint (trace : Transcript) (p : Address) : Prop :=
  ∃ e ∈ trace.body, (∃ i < e.width, p = e.pc + BitVec.ofNat 64 i) ∨
    ∃ a w, (e.read = some (a,w) ∨ e.write = some (a,w)) ∧ ∃ i < w, p = a + BitVec.ofNat 64 i

def Protected (s : Cpu) (p : Address) : Prop :=
  (callerCode s).Contains p ∨ ReadZone s p ∨ (outputLoan s).Contains p ∨
    Discv5.Action.X86_64.Protected (actionBoundary s) p ∨ p = continuation s

def PeerWrites (s : Cpu) (writes : List Address) : Prop := ∀ p ∈ writes, ¬ Protected s p

def Footprint (s : Cpu) (events : Transcript) (p : Address) : Prop :=
  WrapperFootprint events p ∨
    Discv5.Action.X86_64.Footprint (actionBoundary s) events.action p ∨ p = continuation s

def FirstReturn (s : Cpu) (events : Transcript) : Prop :=
  (∀ e ∈ events.body, e.pc ≠ continuation s) ∧
  (∀ e ∈ events.action.body, e.pc ≠ continuation s) ∧
  (∀ e ∈ events.action.child, e.fetch ≠ continuation s)

def ABIPreserved (s t : Cpu) : Prop :=
  t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
  (∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r)

def Safe (g : Grants) (s : Cpu) (events : Transcript) : Prop :=
  (∀ e ∈ events.body, BodyGranted g s e) ∧
  ∃ a b, ActionView a (actionBoundary s) ∧ Discv5.Action.X86_64.Completed a b events.action ∧
    (∀ e ∈ events.action.body, Discv5.Action.X86_64.BodyGranted g a e) ∧
    (∀ e ∈ events.action.child, Discv5.Action.X86_64.ChildGranted g a e)

structure PublishedRecord where
  count : Address
  header : Fin Action.actionHeader → BitVec 8
  deadline : Address

def recordObservation (s t : Cpu) : Option PublishedRecord :=
  (expected s).map fun _ =>
    ⟨t.mem.readSize .q (Discv5.Action.X86_64.countField s),
      fun i => t.mem.read (Discv5.Action.X86_64.output s + BitVec.ofNat 64 i.val),
      t.mem.readSize .q (Discv5.Action.X86_64.output s + 16#64)⟩

def advertisedRecord (expected : Option Record) : Option PublishedRecord :=
  expected.map fun record =>
    ⟨BitVec.ofNat 64 record.reservation.usedAfter, fun i => record.reservation.byte i.val, record.wakeTime⟩

/-- Instruction and memory costs depend on the public retired addresses and
widths, including the checked nested execution. This model assumes ordinary
cacheable memory, fixed public translation and cache conditions, and no
interruption or asynchronous alteration of the private frame. -/
def Cost (wrapper : Access → Nat) (action : Discv5.Action.X86_64.Transcript → Nat)
    (trace : Transcript) : Nat := (trace.body.map wrapper).sum + action trace.action

def requirements : Requirements where
  image := image
  reference := ∀ g extent s t trace, Entry g extent s → Completed s t trace → Result s t
  abi := ∀ g extent s t trace, Entry g extent s → Completed s t trace → ABIPreserved s t
  memorySafety := ∀ g extent s t trace, Entry g extent s → Completed s t trace → Safe g s trace
  termination := ∀ g extent s, Entry g extent s →
    ∃ t trace, Completed s t trace ∧ trace.length ≤ 352 ∧ FirstReturn s trace ∧
      ∀ u events, Completed s u events → u = t ∧ events = trace
  concurrency := ∀ g extent s t trace writes, Entry g extent s → Completed s t trace → PeerWrites s writes →
    ∀ p, Footprint s trace p → p ∉ writes
  publicTrace := ∀ g h e f s u t v trace other, Entry g e s → Entry h f u → SamePublic s u →
    Completed s t trace → Completed u v other → trace = other
  disclosure := ∀ g h e f s u t v trace other, Entry g e s → Entry h f u → SamePublic s u →
    expected s = expected u → Completed s t trace → Completed u v other →
    trace = other ∧ t.regs.rax = v.regs.rax ∧ recordObservation s t = recordObservation u v
  timing := ∀ wrapper action g h e f s u t v trace other, Entry g e s → Entry h f u → SamePublic s u →
    Completed s t trace → Completed u v other → Cost wrapper action trace = Cost wrapper action other
  effects := ∀ g extent s t trace, Entry g extent s → Completed s t trace → SystemPreserved s t

end Discv5.Wakeup.X86_64
