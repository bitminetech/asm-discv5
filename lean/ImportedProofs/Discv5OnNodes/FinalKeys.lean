import ImportedProofs.Discv5OnNodes.Finished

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


structure FinalKeys (l : Layout) (i : Input) (r s : Reader) (n w : Memory) : Prop where
  row : (chosen i).purpose = 1 → i.active (chosen i).index.toNat ≠ 0 →
    control l i r = control l i s
  used : n.read64 (l.actions.base+16) = w.read64 (l.actions.base+16)

structure CheckState (l : Layout) (i : Input) (d d' : SendMessage.Input)
    (r s : Reader) (n w : Memory) : Prop where
  peer : (chosen i).purpose = 2 →
    RequestEnd.peer (closing l i d r n) = RequestEnd.peer (closing l i d' s w)
  occupied : (chosen i).purpose = 2 → ∀ j < NodeFind.slotCount,
    (((closing l i d r n).peers j).marker != 0#8) = (((closing l i d' s w).peers j).marker != 0#8)

theorem Counted.final_keys (left : Counted l i d code m r n)
    (right : Counted l i d' code t s w)
    (one : Supplied l i d m) (two : Supplied l i d' t)
    (v : Views a m) (v' : Views b t)
    (src : Selected i → Sources l i m) (dst : Selected i → Sources l i t)
    (id : a.node (l.state+72#64) = b.node (l.state+72#64))
    (dist : distances m (requestPtr l i) = distances t (requestPtr l i))
    (rows : (activeRow a l i).map lookupKeys = (activeRow b l i).map lookupKeys)
    (used : d.used = d'.used) :
    FinalKeys l i r s n w := by
  obtain ⟨p,u,first,row,amount⟩ := left.finished
  obtain ⟨q,z,second,row',amount'⟩ := right.finished
  have req := first.same_request second v v' dist
  have seeds := seed_agree one two v v' id req rows used
  have output := seeds.accumulate i.query (stop i.query)
  obtain ⟨k,loop,_,trail⟩ := first
  obtain ⟨k',loop',_,trail'⟩ := second
  have f := trail.tracks a v (src loop.selected)
  have g := trail'.tracks b v' (dst loop'.selected)
  constructor
  · intro lookup active
    have state := left.1.choose_spec.1
    have live : r.word ((lookupArea l (rowIndex i)).base+32) ≠ 0 := by
      rw [state.views.word,state.ending.flag lookup]
      exact active
    obtain ⟨pick,addr⟩ := state.ending.address state.views lookup live
    have eq : (activeRow r l i).map lookupKeys = (activeRow s l i).map lookupKeys := by
      rw [row,row',f.rows,g.rows,output.rows]
    simp only [activeRow,pick,Option.map_some,Option.some.injEq,addr] at eq
    exact eq
  · have eq : k = k' := f.used.trans (output.used.trans g.used.symm)
    rw [amount,amount',loop.core.used,loop'.core.used,eq]
    rfl

end Discv5.OnNodes
