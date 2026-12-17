import ImportedProofs.Discv5OnNodes.Row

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
open NodesRecord (peerCount lookupAt)
open LookupAdvance (lookupArea Peers)
open OnPong (reserve borrow)
variable {l : Layout} {m : Memory} {r : Reader} {k : Fin 4}
  {d : SendMessage.Input} {b : Fin 32} {i : Input} {code : Word → Prop}

def rowIndex (i : Input) : Fin 4 :=
  ⟨(chosen i).index.toNat % 4,Nat.mod_lt _ (by decide)⟩

def activeRow (r : Reader) (l : Layout) (i : Input) :=
  (selected i).map (fun _ => lookupAt r (lookupAddr l i))

def memberAt (m : Memory) (a : Word) : RequestEnd.Peer :=
  ⟨m.read8 (a+104),fun k => if k < 32 then m.read8 (a+num k) else 0,m.read8 (a+106),m.read8 (a+107),
    m.read8 (a+105),m.read64 (a+120)⟩

def ending (l : Layout) (i : Input) (d : SendMessage.Input) (b : Fin 32)
    (r : Reader) (m : Memory) : RequestEnd.Input :=
  let a := (record l b.val).base
  ⟨a,(chosen i).purpose,1,fun k => if k < 32 then m.read8 (a+num k) else 0,d.now,l.state+2096,
    fun n => memberAt m (Reference.NodeRemove.slotAddress (l.state+2096) (n % NodeFind.slotCount)),
    (lookupArea l (rowIndex i)).base,liveRow r m l (rowIndex i) d b⟩

structure EndingAt (l : Layout) (i : Input) (m : Memory) : Prop where
  purpose : m.read8 ((record l (indexOf i)).base+126) = (chosen i).purpose
  index : m.read8 ((record l (indexOf i)).base+127) = (chosen i).index
  bound : (chosen i).purpose = 1 → (chosen i).index.toNat < 4
  flag : (chosen i).purpose = 1 →
    m.read64 ((lookupArea l (rowIndex i)).base+32) = i.active (chosen i).index.toNat

theorem EndingAt.address (h : EndingAt l i m) (v : Views r m)
    (purpose : (chosen i).purpose = 1)
    (live : r.word ((lookupArea l (rowIndex i)).base+32) ≠ 0) :
    selected i = some (rowIndex i).val ∧ lookupAddr l i = (lookupArea l (rowIndex i)).base := by
  rw [v.word,h.flag purpose] at live
  have idx : (rowIndex i).val = (chosen i).index.toNat := Nat.mod_eq_of_lt (h.bound purpose)
  have sel : selected i = some (rowIndex i).val := by
    rw [idx,selected,selectLookup,if_pos ⟨purpose,live⟩]
  exact ⟨sel,by rw [lookupAddr,sel];rfl⟩

theorem EndingAt.layout (h : EndingAt l i m) (v : Views r m) (limit : BoundedRow l i m) :
    RequestEnd.LayoutAt l (ending l i d b r m) d b := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro purpose live
  obtain ⟨sel,addr⟩ := h.address v purpose live
  have bound := limit _ sel
  rw [addr] at bound
  refine ⟨?_,free_sorted m l b⟩
  change (NodesRecord.peers r (lookupArea l (rowIndex i)).base).length ≤ 16
  rw [NodesRecord.peers_length,peerCount,v.word]
  exact bound

theorem EndingAt.before (h : EndingAt l i m) (v : Views r m)
    (sel : Selected i) (limit : BoundedRow l i m) (good : UsableLookup (activeRow r l i))
    (space : Space l d (reserve l code)) (data : Core m l d) :
    ∃ book : Peers, RequestEnd.Before l (ending l i d ⟨indexOf i,sel.index⟩ r m)
      book d (borrow l code) ⟨indexOf i,sel.index⟩ m := by
  let b : Fin 32 := ⟨indexOf i,sel.index⟩
  let endInput := ending l i d b r m
  have recipients : ∃ book : Peers, endInput.purpose = 1 → RequestEnd.LookupAt l endInput book m := by
    by_cases take : (chosen i).purpose = 1 ∧ r.word ((lookupArea l (rowIndex i)).base+32) ≠ 0
    · obtain ⟨used,ptr⟩ := h.address v take.1 take.2
      have row : UsableRow (lookupAt r (lookupArea l (rowIndex i)).base) := by
        apply good
        rw [activeRow,used,ptr];rfl
      obtain ⟨book,remains⟩ := v.live_peers d b row
      exact ⟨book,fun _ => ⟨(v.word _).symm,fun _ => remains⟩⟩
    · exact ⟨fun _ => d,fun tag => ⟨(v.word _).symm,fun on => False.elim (take ⟨tag,on⟩)⟩⟩
  obtain ⟨book,lookup⟩ := recipients
  refine ⟨book,h.layout v limit,space,data,⟨?_,h.purpose,?_⟩,
    ?_,lookup,free_sorted m l b,free_mem m l b⟩
  · intro j hj
    simp only [ending,if_pos hj]
  · intro purpose
    change m.read8 ((record l (indexOf i)).base+127) = BitVec.ofNat 8 (rowIndex i).val
    rw [h.index,show (rowIndex i).val = (chosen i).index.toNat from Nat.mod_eq_of_lt (h.bound purpose),
    BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · intro _ n hn
    simp only [RequestEnd.peerBase,ending,Nat.mod_eq_of_lt hn]
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
    intro j hj
    simp only [memberAt,if_pos hj]

end Discv5.OnNodes
