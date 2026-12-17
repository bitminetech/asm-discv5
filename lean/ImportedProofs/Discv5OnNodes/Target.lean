import ImportedProofs.Discv5OnNodes.Tally

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Arm64 (Memory)
open LookupAdvance (lookupArea)
variable {l : Layout} {i : Input} {m : Memory}

theorem index_value (h : Selected i) (r : Routing l i m) (tag : (chosen i).purpose = 1) :
    (rowIndex i).val = (chosen i).index.toNat := Nat.mod_eq_of_lt (h.lookup_bound r tag)

theorem chosen_index (h : Selected i) (r : Routing l i m) (tag : (chosen i).purpose = 1) :
    (m.read8 (requestPtr l i + 127)).zeroExtend 64 = num (rowIndex i).val := by
  have data : DetailAt m (requestPtr l i) (chosen i) := r.details _ h.index
  rw [index_value h r tag,data.index,widen]

def activeFlag (i : Input) := i.active (chosen i).index.toNat

theorem chosen_active (h : Selected i) (r : Routing l i m) (tag : (chosen i).purpose = 1) :
    m.read64 ((lookupArea l (rowIndex i)).base+32#64) = activeFlag i := by
  have flag := r.flags (rowIndex i)
  rw [index_value h r tag] at flag
  exact flag

theorem active_addr (h : Selected i) (r : Routing l i m) (tag : (chosen i).purpose = 1) :
    lookupAddr l i = if activeFlag i = 0 then 0 else (lookupArea l (rowIndex i)).base := by
  change lookupAddr l i = if activeFlag i = 0 then 0 else l.state + num (238000 + 1848 * (rowIndex i).val)
  rw [index_value h r tag]
  unfold lookupAddr selected selectLookup
  by_cases live : activeFlag i = 0
  · rw [if_neg (fun p => p.2 live),if_pos live]; rfl
  · rw [if_pos ⟨tag,live⟩,if_neg live]; rfl

end Discv5.OnNodes
