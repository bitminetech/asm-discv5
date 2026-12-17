import ImportedProofs.Discv5OnNodes.DecideTable

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open OnAddNode (Reader TableSame)
open Arm64 (Memory)
open LookupAdvance (Unchanged)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n : Memory} {r s : Reader}

theorem Views.snapshot (before : Views r m) (after : Views s n) (v : l.Valid d)
    (core : Core m l d) (same : Unchanged l m n) :
    TableSame (s.table l.scratch.base) (r.table l.scratch.base) := by
  have work : s.Same r l.scratch.base 32 := by
    intro k fit
    rw [before.byte,after.byte]
    exact (OnPong.unchanged_scratch same v).octet k (by have := v.room; omega)
  have st : s.Same r l.state 245392 := by
    intro k fit
    rw [before.byte,after.byte]
    exact (same.state v).octet k fit
  have old : r.word (l.scratch.base+8#64) = l.state := (before.word _).trans core.state
  have new : s.word (l.scratch.base+8#64) = l.state :=
    (work.slice 8 8 (by decide)).word.trans old
  unfold Reader.table
  rw [old,new]
  refine ⟨(st.slice 72 32 (by decide)).node,rfl,(work.slice 24 8 (by decide)).word,
    (st.slice 168 8 (by decide)).word,st.policy,?_⟩
  intro j fit
  change j < 442 at fit
  have area : s.Same r (l.state+2096#64) (442*448) := st.slice 2096 _ (by decide)
  exact (area.slice (448*j) 448 (by omega)).slot

end Discv5.OnNodes
