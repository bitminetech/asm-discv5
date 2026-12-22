import ImportedProofs.Secp256k1Sign.StepClockKeep
import ImportedProofs.Secp256k1Sign.StepQueueData
import ImportedProofs.Secp256k1Sign.StepCursor

namespace Discv5.Step

open Arm64 (Memory)
open Zero.ARM64 (Within)

set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

/-- The dispatcher reloads the offset but reuses the original end pointer. -/
def firstEvent (m : Memory) (events : Word) := events + m.read64 (events+8)

def StreamBytes (m : Memory) (events : Word) (n : Nat) (q : Word) :=
  Within (events+8) 8 q ∨ Within (firstEvent m events) n q

def Restart (m : Memory) (events stop : Word) (i : Input) (es : List Event) :=
  Cursor m.read8 (firstEvent m events) stop i.events 0 i.count es

variable {m n : Memory} {events stop state scratch actions time : Word}
  {i : Input} {es : List Event}

theorem Restart.begin (ready : i.check = .ready es)
    (pos : (firstEvent m events).toNat + i.count = stop.toNat)
    (aligned : (firstEvent m events).toNat % 8 = 0)
    (data : EventBytes m.read8 (firstEvent m events) i.events 0 i.count) :
    Restart m events stop i es :=
  ⟨pos,aligned,data,((ready_iff _ _).mp ready).2.1⟩

theorem Restart.keep (h : Restart m events stop i es)
    (same : ∀ p, StreamBytes m events i.count p → n.read8 p = m.read8 p) :
    Restart n events stop i es ∧ firstEvent n events = firstEvent m events := by
  have off : firstEvent n events = firstEvent m events :=
    congrArg (events + ·) (read_protected (P := StreamBytes m events i.count) same _
      (fun j hj => .inl ⟨j,hj,rfl⟩))
  unfold Restart
  rw [off]
  refine ⟨⟨h.position,h.aligned,?_,h.checked⟩,rfl⟩
  intro j hj
  exact (same _ (.inr ⟨j,hj,rfl⟩)).trans (h.bytes j hj)

theorem Restart.clock (h : Restart m events stop i es)
    (apart : ∀ q, StreamBytes m events i.count q → ¬Within (state+152) 8 q ∧ ¬Within scratch 32 q) :
    Restart (clockMemory m state scratch actions time) events stop i es := by
  apply And.left (h.keep (n := clockMemory m state scratch actions time) ?_)
  intro q hq
  unfold Arm64.Memory.read8
  rw [clock_outside _ _ (apart q hq).1 (apart q hq).2]

theorem Restart.queued (h : Restart m events stop i es)
    (apart : ∀ q, Within (firstEvent m events) i.count q → ¬Within (actions+8) 16 q) :
    Cursor (queueMemory m actions).read8 (firstEvent m events) stop i.events 0 i.count es := by
  refine ⟨h.position,h.aligned,?_,h.checked⟩
  intro j hj
  refine Eq.trans ?_ (h.bytes j hj)
  unfold RecordBuild.Change.window Arm64.Memory.read8
  rw [queue_outside _ _ _ (apart _ ⟨j,hj,rfl⟩)]

end Discv5.Step
