import ImportedProofs.Discv5Timers.History
namespace Discv5.Timers
open RequestDispatch
open SendMessage (Layout)
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open LookupAdvance (lookupArea candidateArea Remaining StateAt)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input} {i : Input}
  {j : Nat} {k : Fin 4} {m n : Memory} {r : Fin 32}


def SaveFrame (l : Layout) (code : Word → Prop) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ (own l).Contains q → n.read8 q = m.read8 q

theorem SaveFrame.same (h : SaveFrame l code m n) (g : Bounds l code) :
    LookupAdvance.Unchanged l m n :=
  fun q hit => h q (g.data hit).1 (g.data hit).2

theorem SaveFrame.text (h : SaveFrame l code m n) (g : Bounds l code) :
    ∀ q, code q → n.read8 q = m.read8 q :=
  fun q hit => h q (g.text hit).1 (g.text hit).2.1

theorem Transport.same (t : Transport l code m i.now d) (h : LookupAdvance.Unchanged l m n) :
    Transport l code n i.now d := by
  have v := t.space.valid
  have pre : SendMessage.Within (SendMessage.workPrefix l) l.scratch :=
    t.space.scratch_inside (by decide) (by decide)
  have stable : Protected l m n :=
    ⟨⟨pre.1,fun q b => h q (.inr (.inl (pre.2 q b)))⟩,
      ⟨v.actions.1,fun q b => h q (.inr (.inr b))⟩,fun q b _ _ => h q (.inl b)⟩
  exact ⟨t.space,stable.core v t.core,t.clock⟩

end Discv5.Timers
