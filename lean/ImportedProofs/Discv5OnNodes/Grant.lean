import ImportedProofs.Discv5OnNodes.Site

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open OnPong (top own outer reserve Below Bounds borrow)
open Crypto.Baseline (Address)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m : Arm64.Memory}
  {x : Item} {j : Nat} {code : Address → Prop} {q : Address}

theorem visit_apart (g : Bounds l code) (v : Space l d (reserve l code))
    (hit : (visitLayout l i j x).stack.Contains q) :
    ¬ (borrow l code q ∨ Reply.Data l q) := by
  rcases stack_placed g v.valid hit with below | stack
  · exact below.separate g v
  rintro (keep | data)
  · exact (v.text q (.inl (.inl keep))).2 (.inl stack)
  rcases data with state | scratch | queue
  · exact v.valid.stackState q ⟨stack,state⟩
  · exact v.valid.stackScratch q ⟨stack,scratch⟩
  · exact v.valid.stackActions q ⟨stack,queue⟩

theorem sp_aligned (g : Bounds l code) (v : l.Valid d) :
    (entrySP l).toNat % 16 = (machine l).linkBytes := by
  have align := g.aligned v
  have sum := sp_nat g
  simp only [Layout.linkBytes,PacketEncode.Frame.linkSize,machine] at sum ⊢
  cases e : l.isa <;> simp [e,OnAddNode.Target.linkBytes] at sum ⊢ <;> omega

theorem visit_valid (g : Bounds l code) (v : Space l d (reserve l code))
    (h : Supplied l i d m) (sel : Selected i) (child : Child i.query j x) :
    (visitLayout l i j x).Valid := by
  have valid := v.valid
  have room := valid.capacity
  have size := valid.queue
  have low := h.decoded.low
  have cap := h.decoded.capacity
  have fit := h.decoded.fits
  have align := h.decoded.aligned
  have index := Nat.lt_of_lt_of_le child.bounds.1 child.bounds.2.2
  have apart (q : Address) (k : (visitLayout l i j x).stack.Contains q) :=
    visit_apart g v k
  refine ⟨valid.scratch.1,valid.room,valid.scratch.2,valid.state.1,valid.state.2,valid.actions.1,
    ?_,valid.actions.2,?_,?_,?_,?_,?_,?_,?_,stack_range g valid,sp_aligned g valid,
    sel.index,?_,?_,?_,?_,le_rfl⟩
  · change 24 ≤ l.actions.bytes
    omega
  · change l.actions.bytes % 8 = 0
    rw [size]
    exact valid.aligned.1
  · exact fun q state scratch => valid.stateScratch q ⟨state,scratch⟩
  · exact fun q state action => valid.stateActions q ⟨state,action⟩
  · exact fun q scratch action => valid.scratchActions q ⟨scratch,action⟩
  · exact fun q state k => apart q k (.inr (.inl state))
  · exact fun q scratch k => apart q k (.inr (.inr (.inl scratch)))
  · exact fun q action k => apart q k (.inr (.inr (.inr action)))
  · exact fun _ hit => (sel.lookup_valid h.routing hit).1
  · change 24 ≤ i.query.offset.toNat + 32*j
    omega
  · change i.query.offset.toNat + 32*j + 32 ≤ 24 + 32*1280
    omega
  · change (i.query.offset.toNat + 32*j) % 8 = 0
    omega

end Discv5.OnNodes
