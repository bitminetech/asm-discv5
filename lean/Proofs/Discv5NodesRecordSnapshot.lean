import Proofs.Discv5NodesRecordPeers
import Proofs.Discv5NodesRecordRoute

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader Inside TableSame window window_base window_inside)
open Discv5.Reference.CandidateFind (slotAddress)

variable {l : Layout} {m n : Reader}

/-- The lookup counter and candidate array can change before NodeAdd.
Neither can overlap the table or any policy field read by NodeAdd. -/
def LookupWrite (l : Layout) (a : Address) : Prop :=
  ∃ i, l.lookupIndex = some i ∧ (l.found.Contains a ∨ l.candidates.Contains a)

theorem lookup_write_inside {a : Address} (v : l.Valid) (h : LookupWrite l a) :
    l.stateRegion.Contains a ∧ ¬l.header.Contains a ∧ ¬l.table.Contains a ∧ ¬l.request.Contains a := by
  obtain ⟨i,slot,hit⟩ := h
  obtain ⟨count,values,_⟩ := Layout.lookup_writes v slot
  have row := hit.elim (count.2 a) (values.2 a)
  obtain ⟨req,table,header⟩ := Layout.lookup_separate v slot
  exact ⟨(Layout.lookup_bounds v slot).1.2 a row,fun h => header a h row,
    fun h => table a h row,fun h => req a h row⟩

theorem table_preserved (v : l.Valid)
    (frame : ∀ a, l.context.Contains a ∨ l.stateRegion.Contains a →
      ¬LookupWrite l a → m.byte a = n.byte a)
    (ptr : n.word (l.workspace.base+8#64) = l.state) :
    m.word (l.workspace.base+8#64) = l.state ∧
      TableSame (m.table l.workspace.base) (n.table l.workspace.base) := by
  have work : m.Same n l.workspace.base 32 := by
    intro i hi
    have hit : l.context.Contains (l.workspace.base + BitVec.ofNat 64 i) := by
      change l.context.Contains (l.context.base + BitVec.ofNat 64 i)
      rw [Region.Contains,window_base (Layout.context_inside v).1 (show i < l.context.size from hi)]
      have size : l.context.size = 32 := rfl
      omega
    exact frame _ (.inl hit) (fun h => v.stateWorkspace _ (lookup_write_inside v h).1
      ((Layout.context_inside v).2 _ hit))
  have st : m.Same n l.state (2096+442*448) := by
    intro i hi
    have fit : i < l.stateRegion.size := by change i < 245392; omega
    have loc : (l.state+BitVec.ofNat 64 i).toNat = l.state.toNat + i := window_base v.stateValid fit
    have hit : l.stateRegion.Contains (l.state + BitVec.ofNat 64 i) := by
      change l.state.toNat ≤ _ ∧ _ < l.state.toNat + 245392
      omega
    apply frame _ (.inr hit)
    intro h
    obtain ⟨_,header,table,_⟩ := lookup_write_inside v h
    by_cases small : i < 2096
    · apply header
      change l.state.toNat ≤ _ ∧ _ < l.state.toNat + 2096
      omega
    · apply table
      have base : l.table.base.toNat = l.state.toNat + 2096 :=
        window_base v.stateValid (by change 2096 < 245392; decide)
      rw [Region.Contains,base]
      change _ ∧ _ < _ + 442*448
      omega
  have start : m.word (l.workspace.base+8#64) = l.state := (work.slice 8 8 (by decide)).word.trans ptr
  refine ⟨start,?_⟩
  unfold Reader.table
  rw [start,ptr]
  refine ⟨(st.slice 72 32 (by decide)).node,rfl,(work.slice 24 8 (by decide)).word,
    (st.slice 168 8 (by decide)).word,?_,?_⟩
  · change m.policy l.state = n.policy l.state
    unfold Reader.policy
    rw [(st.slice 0x810 8 (by decide)).word,(st.slice 0x808 8 (by decide)).word,
      (st.slice 0x818 8 (by decide)).word,(st.slice 0x820 8 (by decide)).word,
      (st.slice 0x828 8 (by decide)).word]
  · intro i hi
    change i < 442 at hi
    have tableBytes : m.Same n (l.state+2096#64) (442*448) := st.slice 2096 _ (by decide)
    exact (tableBytes.slice (448*i) 448 (by omega)).slot

theorem peer_preserved {a : Address} (same : m.Same n a 104) : peerAt m a = peerAt n a := by
  unfold peerAt
  have head : m.Same n a 32 := fun i hi => same i (by omega)
  rw [head.node]
  congr 1
  apply List.map_congr_left
  intro i hi
  exact same.slice 32 72 (by decide) i (List.mem_range.mp hi)

theorem peers_preserved {base : Address} (same : m.Same n (base+48#64) 1800)
    (limit : peerCount n base ≤ 16) : peers m base = peers n base := by
  have count : peerCount m base = peerCount n base :=
    congrArg BitVec.toNat (Reader.Same.word (fun i hi => same i (by omega)))
  unfold peers
  rw [count]
  apply List.map_congr_left
  intro i hi
  have fit := List.mem_range.mp hi
  have address : base+48#64+BitVec.ofNat 64 (8+i*112) = slotAddress base i := by
    change base+BitVec.ofNat 64 48+_ = base+BitVec.ofNat 64 (56+i*112)
    rw [BitVec.add_assoc,← BitVec.ofNat_add,← Nat.add_assoc 48 8 (i*112)]
  have slot := same.slice (8+i*112) 112 (by omega)
  rw [address] at slot
  have full : m.Same n (slotAddress base i) 104 := fun j hj => slot j (by omega)
  dsimp only [peerSlot]
  rw [peer_preserved full,(slot.slice 104 8 (by decide)).word]

end Discv5.NodesRecord
