import ImportedProofs.Discv5RequestDispatch.Commit

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

open Reply (footprint loan upper)

variable {l : Layout} {i : Input} {code : Address → Prop} {m n t : Memory}

theorem save_stable (g : Space l i code) (save : Reply.SaveFrame l code m n) : Reply.Stable l m n := by
  apply Reply.stable g.valid
  intro q a _
  exact save q (g.data a).1 (g.data a).2.1

theorem save_text (g : Space l i code) (save : Reply.SaveFrame l code m n) :
    ∀ q, code q → n.read8 q = m.read8 q :=
  fun q hit => save q (.inl hit) (g.text q hit).1

theorem save_core (g : Space l i code) (d : Core m l i) (save : Reply.SaveFrame l code m n) :
    Core n l i := by
  have stable := save_stable g save
  have same : Protected l m n := ⟨stable.work,stable.actions,fun q hit _ _ => stable.state.byte q hit⟩
  exact same.core g.valid d

def Preserved (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, loan l code q → n.read8 q = m.read8 q

theorem Preserved.trans (h : Preserved l code m n) (b : Preserved l code n t) :
    Preserved l code m t := fun q hit => (b q hit).trans (h q hit)

theorem Preserved.text (h : Preserved l code m n) : ∀ q, code q → n.read8 q = m.read8 q :=
  fun q hit => h q (.inl hit)

theorem Preserved.saved (h : Preserved l code m n) :
    ∀ q, (upper l).Contains q → n.read8 q = m.read8 q :=
  fun q hit => h q (.inr hit)

end Discv5.RequestDispatch
