import ImportedProofs.Discv5OnNodes.Pending

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Arm64 (Memory)
open OnAddNode (Reader)
open OnPong (reserve borrow)
open LookupAdvance (Peers Unchanged)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n : Memory}
  {r : Reader} {code : Word → Prop} {used : Nat}

def closingSlot (i : Input) : Fin 32 := ⟨indexOf i % 32,Nat.mod_lt _ (by decide)⟩

theorem closing_index (h : Selected i) :
    closingSlot i = ⟨indexOf i,h.index⟩ := Fin.ext (Nat.mod_eq_of_lt h.index)

def queued (l : Layout) (d : SendMessage.Input) (m : Memory) : SendMessage.Input :=
  withUsed d (m.read64 (l.actions.base+16)).toNat

def closing (l : Layout) (i : Input) (d : SendMessage.Input) (r : Reader) (m : Memory) :=
  ending l i (queued l d m) (closingSlot i) r m

/-- Supply a typed endpoint for each active recipient. The choice is
    irrelevant for inactive slots and non-lookup requests. -/
noncomputable def directory (l : Layout) (a : RequestEnd.Input) (d : SendMessage.Input) (m : Memory) :
    Peers := by
  classical
  exact if h : ∃ book, a.purpose = 1 → RequestEnd.LookupAt l a book m then
    Classical.choose h else fun _ => d

theorem Pending.queue_eq (h : Pending l i (withUsed d used) code r m) :
    queued l d m = withUsed d used := by
  have room : 24+used ≤ d.capacity := h.space.valid.capacity
  have fit : d.capacity < 2^64 := h.space.valid.capacityFits
  change withUsed d (m.read64 (l.actions.base+16)).toNat = _
  rw [h.core.used,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by change used < 2^64;omega)]
  rfl

theorem Pending.close (h : Pending l i (withUsed d used) code r m) (same : Unchanged l m n) :
    ∃ b, RequestEnd.Before l (closing l i d r m)
      (directory l (closing l i d r m) d m) (queued l d m) (borrow l code) b n := by
  rw [closing,h.queue_eq,closing_index h.selected]
  obtain ⟨book,prior⟩ := h.ending.before h.views h.selected h.limit h.good h.space h.core
  let a := OnNodes.ending l i (withUsed d used) ⟨indexOf i,h.selected.index⟩ r m
  have good : ∃ book, a.purpose = 1 → RequestEnd.LookupAt l a book m := ⟨book,prior.lookup⟩
  have access : a.purpose = 1 → RequestEnd.LookupAt l a (directory l a d m) m := by
    rw [directory,dif_pos good]
    exact Classical.choose_spec good
  exact ⟨_,RequestEnd.Before.keep {prior with lookup := access} same⟩

end Discv5.OnNodes
