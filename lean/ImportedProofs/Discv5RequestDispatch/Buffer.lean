import ImportedProofs.Discv5RequestDispatch.Sent

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

/-- The selected record and the transport snapshot before formatting. -/
structure Buffer (l : Layout) (i : Input) (j : Fin 32) (w : Wire) (m : Memory) : Prop where
  core : Core m l i
  origin : l.origin = .request j
  peer : Node m (record l j.val).base i
  value : wireAt m l j.val = w
  fit : (m.read8 ((record l j.val).base+136)).toNat ≤ 3

variable {l : Layout} {i : Input} {code : Address → Prop} {w : Wire} {j : Fin 32} {m n : Memory}

theorem Buffer.before (b : Buffer l i j w m) : Reply.Before m l i :=
  b.core.before b.origin b.peer

theorem Buffer.valid (b : Buffer l i j w m) : w.Valid := by
  rw [← b.value]
  exact readSlot_valid fun _ => b.fit

theorem Buffer.stable (b : Buffer l i j w m) (v : l.Valid i) (h : Reply.Stable l m n) :
    Buffer l i j w n := by
  have same : Protected l m n := ⟨h.work,h.actions,fun q hit _ _ => h.state.byte q hit⟩
  have slot := h.state.inside (record_inside v j.isLt)
  have seq := h.state.inside (seq_inside v)
  refine ⟨same.core v b.core,b.origin,node_same slot b.peer,(wire_same slot seq b.fit).trans b.value,?_⟩
  have count : n.read8 ((record l j.val).base+136) = m.read8 ((record l j.val).base+136) :=
    slot.octet 136 (by change 136 < 152; decide)
  rw [count]
  exact b.fit

theorem call_text (g : Space l i code) (h : Reply.CallFrame l code m n) :
    ∀ q, Reply.loan l code q → n.read8 q = m.read8 q :=
  fun q hit => h q (hit.elim Or.inl fun e => .inr (.inl e))
    fun bad => g.separate q hit (.inl bad)

end Discv5.RequestDispatch
