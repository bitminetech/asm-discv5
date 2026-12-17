import ImportedProofs.Discv5OnNodes.Membership

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open OnAddNode (Reader)
open Arm64 (Memory)
open RequestEnd (nodeAreaAt node_inside node_apart)
open OnPong (reserve)
open SendMessage (offset_within)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)

variable {l : Layout} {i : Input} {d d' : SendMessage.Input} {m n t w : Memory}
  {code : Word → Prop} {r s a b : Reader}

def SameSlots (l : Layout) (r s : Reader) :=
  ∀ j < NodeFind.slotCount, ((r.table l.scratch.base).slots j) = ((s.table l.scratch.base).slots j)

theorem Views.slots (v : Views r n) (v' : Views s t)
    (one : Core n l d) (two : Core t l d')
    (bytes : ∀ j < NodeFind.slotCount, SameBytes n t (nodeAreaAt l j)) :
    SameSlots l s r := by
  intro j fit
  have first : r.word (l.scratch.base+8#64) = l.state := (v.word _).trans one.state
  have second : s.word (l.scratch.base+8#64) = l.state := (v'.word _).trans two.state
  simp only [Reader.table,first,second]
  have addr : Reference.NodeCount.slotAddress (l.state+2096#64) j = (nodeAreaAt l j).base := by
    change l.state + 2096#64 + BitVec.ofNat 64 (448*j) = l.state + BitVec.ofNat 64 (2096+448*j)
    rw [BitVec.ofNat_add,← BitVec.add_assoc]
  rw [addr]
  apply Reader.Same.slot
  intro k bound
  rw [v.byte,v'.byte]
  exact (bytes j fit).octet k bound

theorem Pending.slots (prior : Pending l i d code r n) (post : Pending l i d' code s t)
    {off : Nat} {value : Word} (fits : off+1 ≤ 152)
    (store : Store l (reserve l code) n t (requestPtr l i+num off) 1 value) :
    SameSlots l s r := by
  let slot : Fin 32 := ⟨indexOf i,prior.selected.index⟩
  have good := prior.space.valid
  have part := offset_within (record_inside good slot.isLt).1 fits (by decide)
  have patch : Edit l (reserve l code) (atOffset (record l slot.val) off 1) n t :=
    store.edit part.1
  exact prior.views.slots post.views prior.core post.core (fun _ fit =>
    (patch.enlarge part).field prior.space (node_inside good fit) (node_apart good fit slot))

theorem Limited.slots (h : Limited l i d code m r n) :
    ∃ a u, Scanned l i d code m a u ∧ SameSlots l r a := by
  obtain ⟨u,a,scan,change⟩ := h.2.2.2
  have prior := scan.choose_spec.1.pending
  have post := h.1.choose_spec.1
  refine ⟨a,u,scan,?_⟩
  split at change
  · exact prior.slots post (off := 138) (by decide) change
  · subst n
    exact prior.views.slots post.views prior.core post.core (fun _ fit =>
      ⟨(node_inside prior.space.valid fit).1,fun _ _ => rfl⟩)

theorem Counted.slots (h : Counted l i d code m r n) :
    ∃ a u, Scanned l i d code m a u ∧ SameSlots l r a := by
  obtain ⟨u,a,prior,change⟩ := h.2.2.2
  obtain ⟨b,t,scan,old⟩ := prior.slots
  have last := prior.1.choose_spec.1.slots h.1.choose_spec.1 (off := 137) (by decide) change
  exact ⟨b,t,scan,fun j fit => (last j fit).trans (old j fit)⟩

theorem Members.transfer (h : Members (a.table l.scratch.base) (b.table l.scratch.base))
    (one : SameSlots l r a) (two : SameSlots l s b) :
    Members (r.table l.scratch.base) (s.table l.scratch.base) := by
  constructor
  · intro j fit
    rw [one j fit,two j fit,h.marker j fit]
  · intro j fit
    rw [one j fit,two j fit]
    exact h.id _ fit

end Discv5.OnNodes
