import Reference.Discv5StepDispatch
import Reference.Discv5Timers
import Reference.Discv5Wakeup
import ImportedProofs.Discv5ReseedARM64.Reference

namespace Discv5.Step

open EthLibPacket.Networking.Discv5 (NodeId)

structure Tick where
  now : Word
  entropy : Vector UInt8 32

structure Input where
  node : NodeId
  prior : Word
  key : Vector UInt8 32
  tick : Tick
  scratch : Nat
  events : Stream
  count : Nat
  capacity : Nat

structure Start where
  now : Word
  key : Vector UInt8 32
  offset : Nat
  used : Nat
  work : List Command

def Input.check (i : Input) := preflight i.scratch i.events i.count i.capacity

/-- Commit after the last validation. Dispatch sees the new key and time,
    and an empty action buffer even if the caller reused it. -/
def start (i : Input) (es : List Event) : Start :=
  ⟨if i.prior ≤ i.tick.now then i.tick.now else i.prior,Reseed.reference i.key i.tick.entropy,
   Action.bufferHeader,0,commands i.node i.events es⟩

def prepare (i : Input) : Option Start :=
  match i.check with
  | .ready es => some (start i es)
  | _ => none

/-- Timers sample the table after event processing. Wakeup reads the
    deadlines and queue count after the last timer action. -/
def Start.timers (s : Start) (view : Timers.Input) (allocated : Bool) :=
  Timers.reference { view with now := s.now } allocated

def Input.wakeup (i : Input) (used : Nat) (ping refresh : Word)
    (requests : List Wakeup.Request) :=
  Wakeup.reference i.capacity used ping refresh requests

theorem prepared_iff (i : Input) (s : Start) :
    prepare i = some s ↔ ∃ es, 65536 ≤ i.scratch ∧ Checked i.events 0 i.count es ∧
      room es.length ≤ i.capacity ∧ start i es = s := by
  constructor
  · unfold prepare
    split
    · rename_i es ok
      intro eq
      obtain ⟨space,checked,fit⟩ := (ready_iff _ _).mp ok
      exact ⟨es,space,checked,fit,Option.some.inj eq⟩
    all_goals simp
  · rintro ⟨es,space,checked,fit,rfl⟩
    have ok : i.check = .ready es := (ready_iff _ _).mpr ⟨space,checked,fit⟩
    rw [prepare,ok]

theorem rejected_iff (i : Input) : prepare i = none ↔ i.check.status ≠ 0 := by
  unfold prepare
  cases i.check <;> simp [Verdict.status]

theorem committed {i : Input} {s : Start} (ok : prepare i = some s) :
    i.prior ≤ s.now ∧ i.tick.now ≤ s.now ∧ (s.now = i.prior ∨ s.now = i.tick.now) ∧
    s.key = Reseed.reference i.key i.tick.entropy ∧ s.offset = 24 ∧ s.used = 0 := by
  obtain ⟨_,_,_,_,rfl⟩ := (prepared_iff _ _).mp ok
  refine ⟨?_,?_,?_,rfl,rfl,rfl⟩
  · simp only [start,BitVec.le_def]; split <;> omega
  · simp only [start,BitVec.le_def]; split <;> omega
  · simp only [start]; split <;> simp

end Discv5.Step
