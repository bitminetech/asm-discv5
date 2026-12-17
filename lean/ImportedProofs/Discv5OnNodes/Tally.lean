import ImportedProofs.Discv5OnNodes.Result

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
open OnPong (reserve)
open SendMessage (Within offset_within)
open SendMessage.Layout (atOffset)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Word → Prop}
  {m n t : Memory} {r s : Reader} {amount off width : Nat} {value : Word}

theorem Scanned.details (h : Scanned l i d code m r n) :
    DetailAt n (requestPtr l i) (chosen i) :=
  h.choose_spec.1.routing.details _ h.choose_spec.1.selected.index

theorem Scanned.known (h : Scanned l i d code m r n) (known : (chosen i).total ≠ 0) :
    Limited l i d code m r n := by
  have a := h.details
  exact ⟨⟨_,h.choose_spec.1.pending,h.choose_spec.2.1⟩,a.seen,
    a.total.trans (receipt_known known _ _).symm,n,r,h,by rw [if_neg known]⟩

theorem request_cell (v : l.Valid d) (h : Selected i)
    (fits : off+width ≤ 152) (pos : 0 < width) :
    Within (atOffset (record l (indexOf i)) off width) l.stateArea :=
  (offset_within (record_inside v h.index).1 fits pos).trans (record_inside v h.index)

theorem Pending.patched (h : Pending l i (withUsed d amount) code r n)
    (queue : Appended l d.used amount m n) (views : Views s t)
    (offset : 128 ≤ off) (pos : 0 < width) (fits : off+width ≤ 152)
    (store : Store l (reserve l code) n t (requestPtr l i + num off) width value) :
    Pending l i (withUsed d amount) code s t ∧ Appended l d.used amount m t := by
  have part := offset_within (record_inside h.space.valid h.selected.index).1 fits pos
  have patch : Edit l (reserve l code) (atOffset (record l (indexOf i)) off width) n t :=
    store.edit part.1
  have safe := (patch.enlarge part).protected h.space (inside_table h.space.valid h.selected.index)
  exact ⟨h.write views offset pos fits store,queue.trans (queue.endAt.same safe.queue)⟩

theorem Pending.other (h : Pending l i d code r n)
    (fits : off + 1 ≤ 152) (store : Store l (reserve l code) n t (requestPtr l i + num off) 1 value)
    {k : Nat} (bound : k + 1 ≤ 152) (ne : k ≠ off) :
    t.read8 (requestPtr l i + num k) = n.read8 (requestPtr l i + num k) := by
  have loc := record_inside h.space.valid h.selected.index
  have patched := offset_within loc.1 fits (by decide)
  have safe := offset_within loc.1 bound (by decide)
  have edit : Edit l (reserve l code) (atOffset (record l (indexOf i)) off 1) n t :=
    store.edit patched.1
  have same := edit.field h.space (safe.trans loc) (by
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact SendMessage.offsets_apart loc.1 (by omega) fits (by decide) (by decide)
    · intro a hit
      exact SendMessage.offsets_apart loc.1 (off := off) (n := 1) (by omega) bound
        (by decide) (by decide) a hit.symm)
  have eq := same.octet 0 (by change 0 < 1; decide)
  simp only [atOffset,BitVec.add_zero] at eq
  exact eq

theorem Scanned.set (h : Scanned l i d code m r n) (views : Views s t)
    (zero : (chosen i).total = 0)
    (store : Store l (reserve l code) n t (requestPtr l i + 138) 1
      (num (limit (chosen i) (reported i)))) :
    Limited l i d code m s t := by
  have prior := h.choose_spec.1.pending
  obtain ⟨post,queue⟩ := prior.patched h.choose_spec.2.1 views (off := 138) (by decide)
    (by decide) (by decide) store
  have same := prior.other (off := 138) (by decide) store (k := 137) (by decide) (by decide)
  refine ⟨⟨_,post,queue⟩,same.trans h.details.seen,?_,n,r,h,by rw [if_pos zero]; exact store⟩
  rw [store.octet]
  change BitVec.ofNat 8 (limit (chosen i) (reported i) % 2^64) = _
  rw [Nat.mod_eq_of_lt (by have := (limit_range (chosen i) (reported i)).2; omega)]
  rfl

theorem Limited.increased (h : Limited l i d code m r n) (views : Views s t)
    (store : Store l (reserve l code) n t (requestPtr l i + 137) 1
      (num ((chosen i).seen.toNat + 1))) :
    Counted l i d code m s t := by
  obtain ⟨amount,prior,old⟩ := h.1
  obtain ⟨post,queue⟩ := prior.patched old views (off := 137) (by decide) (by decide) (by decide) store
  have same := prior.other (off := 137) (by decide) store (k := 138) (by decide) (by decide)
  refine ⟨⟨_,post,queue⟩,?_,same.trans h.2.2.1,n,r,h,store⟩
  rw [store.octet,← received]
  exact byte_seen _ _ _

theorem Counted.extend (h : Counted l i d code m r n) (views : Views s t)
    (more : (response i).extend = some (i.now+1000))
    (store : Store l (reserve l code) n t (requestPtr l i + 128) 8 (i.now+1000)) :
    Result l i d code m t := by
  obtain ⟨amount,prior,old⟩ := h.1
  obtain ⟨_,queue⟩ := prior.patched old views (off := 128) (by decide) (by decide) (by decide) store
  apply Result.extended h more store store.word
  rw [prior.queue_eq]
  exact queue

end Discv5.OnNodes
