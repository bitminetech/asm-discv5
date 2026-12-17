import ImportedProofs.Discv5OnNodes.Loop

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
open PacketEncode (SameBytes)
open LookupAdvance (lookupArea lookup_inside Unchanged)
open SendMessage (offset_within Within)
open SendMessage.Layout (atOffset)
open OnPong (reserve borrow)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n : Memory}
  {r s : Reader} {code : Word → Prop}

structure Pending (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Word → Prop) (r : Reader) (m : Memory) : Prop where
  selected : Selected i
  space : Space l d (reserve l code)
  core : Core m l d
  ending : EndingAt l i m
  limit : BoundedRow l i m
  views : Views r m
  good : UsableLookup (activeRow r l i)
  clock : d.now = i.now

theorem Loop.pending (h : Loop l i d code r m) : Pending l i d code r m :=
  ⟨h.selected,h.space,h.core,h.routing.ending h.selected,h.sources.limit,h.views,h.good,h.clock⟩

def requestPtr (l : Layout) (i : Input) := (record l (indexOf i)).base

theorem Pending.preserve (h : Pending l i d code r m) (views : Views s n)
    (core : Core n l d) (same : ∀ k, SameBytes m n (lookupArea l k))
    (slot : ∀ j < 128, n.read8 (requestPtr l i+num j) = m.read8 (requestPtr l i+num j)) :
    Pending l i d code s n := by
  have small : ∀ k, OnNodes.selected i = some k → k < 4 := by
    intro k pick
    unfold OnNodes.selected selectLookup at pick
    split at pick
    · rename_i yes
      cases pick
      exact h.ending.bound yes.1
    · contradiction
  refine ⟨h.selected,h.space,core,⟨(slot 126 (by decide)).trans h.ending.purpose,
    (slot 127 (by decide)).trans h.ending.index,h.ending.bound,?_⟩,?_,views,?_,h.clock⟩
  · intro purpose
    exact ((same (rowIndex i)).word 32 (by change 32+8 ≤ 1848;decide)).trans (h.ending.flag purpose)
  · intro j pick
    let idx : Fin 4 := ⟨j,small j pick⟩
    have eq : lookupAddr l i = (lookupArea l idx).base := by rw [lookupAddr,pick];rfl
    have prior := h.limit j pick
    rw [eq] at prior ⊢
    exact (congrArg BitVec.toNat ((same idx).word 48 (by change 48+8 ≤ 1848;decide))).le.trans prior
  · rw [active_keep small h.views views h.limit same]
    exact h.good

theorem Pending.write (h : Pending l i d code r m) (views : Views s n)
    {off width : Nat} {value : Word} (offset : 128 ≤ off)
    (pos : 0 < width) (fits : off+width ≤ 152)
    (store : Store l (reserve l code) m n (requestPtr l i + num off) width value) :
    Pending l i d code s n := by
  let b : Fin 32 := ⟨indexOf i,h.selected.index⟩
  have v := h.space.valid
  have loc := record_inside v b.isLt
  have part := offset_within loc.1 (off := off) (n := width) fits pos
  have patch : Edit l (reserve l code) (atOffset (record l b.val) off width) m n :=
    store.edit part.1
  have edit := patch.enlarge part
  have protectedData := edit.protected h.space (inside_table v b.isLt)
  refine h.preserve views (protectedData.core v h.core)
    (fun k => edit.field h.space (lookup_inside v k) (RequestEnd.lookup_apart v k b)) ?_
  have low := offset_within loc.1 (off := 0) (n := 128) (by change 0+128 ≤ 152;decide) (by decide)
  have same := patch.field h.space (low.trans loc)
    (SendMessage.offsets_apart loc.1 (by omega) fits (by decide) pos)
  intro j hj
  have eq := same.octet j hj
  simp only [atOffset,BitVec.add_zero] at eq
  exact eq

end Discv5.OnNodes
