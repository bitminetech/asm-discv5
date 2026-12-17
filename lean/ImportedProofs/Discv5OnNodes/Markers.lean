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
open OnAddNode (Reader)
open OnPong (bytesAt reserve)
open SendMessage (offset_within)
open SendMessage.Layout (atOffset)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {code : Word → Prop} {r : Reader}

structure Markers (l : Layout) (i : Input) (m : Memory) : Prop where
  slot : ∀ k : Fin 32, marker m l k.val = (i.requests k.val).marker
  node : SameId (bytesAt m (requestPtr l i)) (i.requests (indexOf i)).nodeId

theorem Scanned.markers {j : Nat} (h : Scanned l i d code m r n j) : Markers l i n :=
  let loop := h.choose_spec.1
  ⟨fun k => (loop.routing.slots k k.isLt).marker,
    (loop.routing.slots _ loop.selected.index).peer⟩

theorem Markers.write (h : Markers l i m) (prior : Pending l i d code r m)
    {off : Nat} {value : Word} (low : 128 ≤ off) (fits : off+1 ≤ 152)
    (store : Store l (reserve l code) m n (requestPtr l i + num off) 1 value) :
    Markers l i n := by
  let b : Fin 32 := ⟨indexOf i,prior.selected.index⟩
  have loc := record_inside prior.space.valid b.isLt
  have area := offset_within loc.1 (off := off) (n := 1) fits (by decide)
  have patch : Edit l (reserve l code) (atOffset (record l b.val) off 1) m n :=
    store.edit area.1
  have prefixArea := offset_within loc.1 (off := 0) (n := 128)
    (by change 0+128 ≤ 152;decide) (by decide)
  have same := patch.field prior.space (prefixArea.trans loc)
    (SendMessage.offsets_apart loc.1 (by omega) fits (by decide) (by decide))
  have stable (j : Nat) (fit : j < 128) :
      bytesAt n (requestPtr l i) j = bytesAt m (requestPtr l i) j := by
    have eq := same.octet j fit
    simp only [atOffset,BitVec.add_zero] at eq
    exact eq
  refine ⟨?_,fun j fit => (stable j (by omega)).trans (h.node j fit)⟩
  intro k
  rw [← h.slot]
  by_cases eq : k = b
  · subst k
    exact stable 124 (by decide)
  · exact marker_same ((patch.enlarge area).other prior.space eq)

theorem Limited.markers (h : Limited l i d code m r n) : Markers l i n := by
  obtain ⟨u,a,scan,change⟩ := h.2.2.2
  split at change
  · exact scan.markers.write scan.choose_spec.1.pending (off := 138)
      (by decide) (by decide) change
  · rw [change]
    exact scan.markers

theorem Counted.markers (h : Counted l i d code m r n) : Markers l i n := by
  obtain ⟨u,a,limit,change⟩ := h.2.2.2
  exact limit.markers.write limit.1.choose_spec.1 (off := 137) (by decide) (by decide) change

theorem Markers.free (h : Markers l i m) (g : Markers l i n) (b : Fin 32) :
    freeSlots m l b = freeSlots n l b := by
  have eq : (fun j : Fin 32 => j == b || marker m l j.val == 0) =
        (fun j : Fin 32 => j == b || marker n l j.val == 0) := by
      funext j
      rw [h.slot,g.slot]
  unfold freeSlots
  rw [eq]

end Discv5.OnNodes
