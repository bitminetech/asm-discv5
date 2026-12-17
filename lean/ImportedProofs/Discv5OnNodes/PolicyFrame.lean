import ImportedProofs.Discv5OnNodes.DecideTable

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open Discv5.Baseline
open OnAddNode (Reader window window_base)
open NodesRecord.Layout (lookup_writes lookup_bounds)
variable {l : NodesRecord.Layout} {m n : Reader} {p : Address}

def FrameEq (l : NodesRecord.Layout) (m n : Reader) :=
  ∀ a, PreservedByte l a → m.byte a = n.byte a

theorem policy_safe (v : l.Valid) (inside : l.stateRegion.Contains p)
    (low : l.state.toNat + 2056 ≤ p.toNat)
    (high : p.toNat < l.state.toNat + 2096) : PreservedByte l p := by
  apply state_safe v inside
  rintro (timer | table | ⟨idx,slot,hit⟩)
  · have loc : (window l.state 168 8).base.toNat = l.state.toNat + 168 :=
      window_base v.stateValid (by change 168 < 245392; decide : 168 < l.stateRegion.size)
    rw [Region.Contains,loc] at timer
    change _ ∧ p.toNat < l.state.toNat + 168 + 8 at timer
    omega
  · have loc : l.table.base.toNat = l.state.toNat + 2096 :=
      window_base v.stateValid (by change 2096 < 245392; decide : 2096 < l.stateRegion.size)
    exact Nat.not_le.mpr high (loc ▸ table.1)
  · obtain ⟨counter,peers,_⟩ := lookup_writes v slot
    have row := hit.elim (counter.2 p) (peers.2 p)
    obtain ⟨_,origin,addr,_⟩ := lookup_bounds v slot
    have lo := row.1
    rw [origin,addr] at lo
    omega

theorem FrameEq.context (h : FrameEq l m n) (v : l.Valid) :
    m.Same n l.workspace.base 32 := by
  intro i hi
  apply h
  apply context_safe v
  change l.context.Contains (l.context.base + BitVec.ofNat 64 i)
  rw [Region.Contains,window_base (NodesRecord.Layout.context_inside v).1
    (show i < l.context.size from hi)]
  have fit : i < l.context.size := hi
  omega

theorem FrameEq.self_id (h : FrameEq l m n) (v : l.Valid) :
    m.node (l.state+72#64) = n.node (l.state+72#64) := by
  apply Reader.Same.node
  intro i hi
  apply h
  have loc : (l.state+72#64+BitVec.ofNat 64 i).toNat = l.state.toNat + (72+i) := by
    rw [show 72#64 = BitVec.ofNat 64 72 from rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact window_base v.stateValid (show 72+i < l.stateRegion.size by change 72+i < 245392; omega)
  apply stable_state v
  · change l.state.toNat ≤ _ ∧ _ < l.state.toNat + 245392
    omega
  · exact .inl (by omega)

theorem FrameEq.policy (h : FrameEq l m n) (v : l.Valid) : m.policy l.state = n.policy l.state := by
  have octets (k : Nat) (lo : 2056 ≤ k) (hi : k+8 ≤ 2096) :
      m.word (l.state+BitVec.ofNat 64 k) = n.word (l.state+BitVec.ofNat 64 k) := by
    apply Reader.Same.word
    intro i fit
    apply h
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have loc : (l.state + BitVec.ofNat 64 (k+i)).toNat = l.state.toNat+(k+i) :=
      window_base v.stateValid (show k+i < l.stateRegion.size by change k+i < 245392; omega)
    apply policy_safe v
    · change l.state.toNat ≤ _ ∧ _ < l.state.toNat + 245392
      omega
    · omega
    · omega
  unfold Reader.policy
  congr 1
  · exact octets 2064 (by decide) (by decide)
  · exact octets 2056 (by decide) (by decide)
  · exact octets 2072 (by decide) (by decide)
  · exact octets 2080 (by decide) (by decide)
  · exact congrArg (fun z => z != 0) (octets 2088 (by decide) (by decide))

end Discv5.OnNodes
