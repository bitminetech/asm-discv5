import ImportedProofs.Discv5OnNodes.Footprint

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Crypto.Baseline (Address)
open OnPong (Bounds reserve borrow Below footprint top)
open NodesRecord (Owned Borrowed)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {x : Item}
  {j : Nat} {code : Address → Prop} {a : Address}

def Private (l : Layout) (a : Address) := Below l a ∨ SendMessage.privateArea l a

theorem Private.area (hit : Private l a) (g : Bounds l code) (v : Space l d (reserve l code)) :
    footprint l code a := hit.elim (fun b => b.area g v) (fun h => .inr (.inr h))

theorem return_below (g : Bounds l code)
    (hit : (visitLayout l i j x).returnSlot.Contains a) : Below l a := by
  have endPos := sp_nat g
  have low := stack_top g
  have eq : (machine l).linkBytes = l.linkBytes := by
    cases arch : l.isa <;> simp [machine,arch,Layout.linkBytes,PacketEncode.Frame.linkSize,OnAddNode.Target.linkBytes]
  change (entrySP l).toNat ≤ a.toNat ∧ a.toNat < (entrySP l).toNat + (machine l).linkBytes at hit
  exact ⟨by omega,by omega⟩

theorem visit_private (g : Bounds l code) (v : Space l d (reserve l code))
    (hit : Owned (visitLayout l i j x) a) : Private l a := by
  rcases hit with (work | state | queue) | stack
  · exact .inr (.inr (.inr (.inl work)))
  · exact .inr (.inr (.inl state))
  · exact .inr (.inr (.inr (.inr queue)))
  · exact (stack_placed g v.valid stack).imp_right Or.inl

theorem borrowed_private (g : Bounds l code) (v : Space l d (reserve l code))
    (hit : Borrowed (visitLayout l i j x) a) : Private l a :=
  hit.elim (visit_private g v) (fun h => .inl (return_below g h))

theorem private_text (g : Bounds l code) (v : Space l d (reserve l code))
    (hit : Private l a) (keep : borrow l code a) : False :=
  hit.elim (fun b => b.separate g v (.inl keep)) (v.text a (.inl (.inl keep))).2

theorem return_free (g : Bounds l code) (v : Space l d (reserve l code))
    (hit : (visitLayout l i j x).returnSlot.Contains a) :
    ¬ Owned (visitLayout l i j x) a := by
  have safe := (return_below g hit).separate g v
  rintro ((work | state | actions) | stack)
  · exact safe (.inr (.inr (.inl work)))
  · exact safe (.inr (.inl state))
  · exact safe (.inr (.inr (.inr actions)))
  · let r := visitLayout l i j x
    have low : r.sp.toNat ≤ a.toNat := hit.1
    have high : (r.sp - num (NodesRecord.depth r.target)).toNat ≤ a.toNat ∧
        a.toNat < (r.sp - num (NodesRecord.depth r.target)).toNat + NodesRecord.depth r.target := stack
    have room : NodesRecord.depth r.target ≤ r.sp.toNat := stack_range g v.valid
    have eq : (num (NodesRecord.depth r.target)).toNat = NodesRecord.depth r.target :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt room r.sp.isLt)
    rw [BitVec.toNat_sub_of_le (by change (num (NodesRecord.depth r.target)).toNat ≤ r.sp.toNat; rw [eq];exact room),eq] at high
    omega

structure VisitRights (l : Layout) (read write : Address → Prop) : Prop where
  readable : ∀ a, Private l a → read a
  writable : ∀ a, Private l a → write a

theorem VisitRights.grant {read write : Address → Prop} (r : VisitRights l read write)
    (g : Bounds l code) (v : Space l d (reserve l code)) :
    NodesRecord.AccessRights (visitLayout l i j x) read write :=
  ⟨fun a h => r.readable a (borrowed_private g v h),
    fun a h => r.writable a (visit_private g v h)⟩

end Discv5.OnNodes
