import ImportedProofs.Discv5RequestDispatch.Edit

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {code : Address → Prop} {m n t u : Memory} {j : Fin 32}

/-- Commit the exact nonce returned for this packet. In particular the
    challenge is recorded even when the action queue was full. -/
structure Deposited (l : Layout) (i : Input) (j : Fin 32) (code : Address → Prop)
    (m n t : Memory) : Prop where
  sent : Sent l i code m n
  stored : Bytes t ((record l j.val).base+112) (reference i).nonce.toList
  change : Edit l code (challenge l j) n t
  next : Core t l (after i)
  text : ∀ q, Reply.loan l code q → t.read8 q = m.read8 q

theorem deposit (g : Space l i code) (out : Sent l i code m n)
    (push : Reply.CallFrame l code n u)
    (copy : Copied l code ((record l j.val).base+112) l.nonce.base 12 u t) :
    Deposited l i j code m n t := by
  obtain ⟨bytes,edit⟩ := challenge_written g out.result push copy
  have sub := challenge_within g.valid j
  have data := edit.protected g (sub.trans (inside_table g.valid j.isLt))
  have text := edit.text g (sub.trans (record_inside g.valid j.isLt))
  exact ⟨out,bytes,edit,data.core out.valid out.next,fun q hit => (text q hit).trans (out.text q hit)⟩

theorem Deposited.other (h : Deposited l i j code m n t) (g : Space l i code)
    {k : Fin 32} (ne : k ≠ j) : SameBytes m t (record l k.val) :=
  (h.sent.stable.inside (inside_table g.valid k.isLt)).trans
    ((h.change.enlarge (challenge_within g.valid j)).other g ne)

end Discv5.RequestDispatch
