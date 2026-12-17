import ImportedProofs.Discv5OnNodes.Sender
import ImportedProofs.Discv5OnNodes.Bridge
import ImportedProofs.Discv5OnNodes.HandoffKeys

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
open LookupAdvance (lookup_inside lookupArea)
open OnPong (reserve)
open SendMessage (offset_within)
open SendMessage.Layout (atOffset)

variable {l : Layout} {i : Input} {d d' : SendMessage.Input} {m n t w : Memory}
  {code : Word → Prop} {r s a b : Reader}

def CompleteScan (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Word → Prop) (m : Memory) (s : Reader) (n : Memory) :=
  ∃ r u, Scanned l i d code m r u ∧ activeRow s l i = activeRow r l i ∧
    n.read64 (l.actions.base+16) = u.read64 (l.actions.base+16)

theorem CompleteScan.write (h : CompleteScan l i d code m r n)
    {cur : SendMessage.Input} (prior : Pending l i cur code r n) (v : Views s t)
    {off : Nat} {value : Word} (fits : off+1 ≤ 152)
    (store : Store l (reserve l code) n t (requestPtr l i+num off) 1 value) :
    CompleteScan l i d code m s t := by
  let slot : Fin 32 := ⟨indexOf i,prior.selected.index⟩
  have good := prior.space.valid
  have part := offset_within (record_inside good slot.isLt).1 fits (by decide)
  have patch : Edit l (reserve l code) (atOffset (record l slot.val) off 1) n t :=
    store.edit part.1
  have edit := patch.enlarge part
  have same := (edit.protected prior.space (inside_table good slot.isLt)).queue
  have small : ∀ k, selected i = some k → k < 4 := by
    intro k pick
    unfold selected selectLookup at pick
    split at pick
    · rename_i ok
      cases pick
      exact prior.ending.bound ok.1
    · contradiction
  obtain ⟨reader,u,scan,row,used⟩ := h
  refine ⟨reader,u,scan,?_,?_⟩
  · rw [active_keep small prior.views v prior.limit (fun k =>
      edit.field prior.space (lookup_inside good k) (RequestEnd.lookup_apart good k slot)),row]
  · have fit : 16+8 ≤ l.actions.bytes := by
      have room := good.capacity
      rw [good.queue]
      omega
    exact (same.word 16 fit).trans used

theorem Limited.finished (h : Limited l i d code m r n) :
    CompleteScan l i d code m r n := by
  obtain ⟨u,a,scan,change⟩ := h.2.2.2
  have before : CompleteScan l i d code m a u := ⟨_,_,scan,rfl,rfl⟩
  have post := h.1.choose_spec.1
  split at change
  · exact before.write scan.choose_spec.1.pending post.views (off := 138) (by decide) change
  · subst n
    have row := (scan.choose_spec.1.identity post.views (fun _ _ => rfl)).2
    exact ⟨_,_,scan,row,rfl⟩

theorem Counted.finished (h : Counted l i d code m r n) :
    CompleteScan l i d code m r n := by
  obtain ⟨u,a,prior,change⟩ := h.2.2.2
  exact prior.finished.write prior.1.choose_spec.1 h.1.choose_spec.1.views (off := 137)
    (by decide) change

end Discv5.OnNodes
