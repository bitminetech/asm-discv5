import ImportedProofs.Discv5RequestDispatch.Preserve
import ImportedProofs.Discv5RequestStart.Route

namespace Discv5.RequestStart
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open NodesPack (after)
open Crypto.Baseline (Region)

variable {l : Layout} {i : Input} {code : Word → Prop} {m n t : Memory}
  {j : Fin 32} {a : Args}

structure EntryData (l : Layout) (a : Args) (i : Input) (code : Word → Prop) (m : Memory) : Prop where
  space : Space l i code
  ok : a.Valid
  core : Core m l i
  node : Node m a.node i
  source : Source l code a.node
  outside : (⟨a.node,104⟩ : Region).Disjoint (Reply.upper l)

structure Snapshot (l : Layout) (a : Args) (i : Input) (code : Word → Prop) (m n : Memory) : Prop where
  entry : EntryData l a i code m
  save : Reply.SaveFrame l code m n
  data : Core n l i
  peer : Node n a.node i
  source : SameBytes m n ⟨a.node,104⟩
  records : ∀ j : Fin 32, SameBytes m n (record l j.val)
  vacant : RequestStart.vacant l n = RequestStart.vacant l m
  id : next l n = next l m
  wire : message l a n = message l a m

theorem snapshot (h : EntryData l a i code m) (save : Reply.SaveFrame l code m n) :
    Snapshot l a i code m n := by
  have stable := save_stable h.space save
  have node : SameBytes m n ⟨a.node,104⟩ :=
    ⟨h.source.valid,fun q hit => save q (h.source.area q hit) (fun bad => h.outside q ⟨hit,bad⟩)⟩
  have cnt := (stable.state.inside (counter_inside h.space.valid)).first (Nat.le_refl 8)
  have epoch := (stable.state.inside (seq_inside h.space.valid)).first (Nat.le_refl 8)
  have idx : next l n = next l m := congrArg (· + 1) cnt
  have seq : n.read64 (l.state+104) = m.read64 (l.state+104) := epoch
  have slots (z : Nat) (hz : z < 32) := stable.state.inside (record_inside h.space.valid hz)
  refine ⟨h,save,save_core h.space h.core save,?_,node,fun j => slots j.val j.isLt,?_,idx,?_⟩
  · refine ⟨node.initial_bytes (by change i.peer.toList.length ≤ 104; simp) h.node.peer,?_⟩
    intro k
    have copy := node.octet (72+k.val) (by change 72+k.val < 104; omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at copy
    exact copy.trans (h.node.endpoint k)
  · have same (start width : Nat) (bound : start+width ≤ 32) :
        search (marker n l) start width = search (marker m l) start width := by
      induction width generalizing start with
      | zero => rfl
      | succ w ih =>
        rw [search,search,marker_same (slots start (by omega)),ih (start+1) (by omega)]
    exact same 0 32 (by decide)
  · rw [message,message,idx,seq]

structure Allocated (l : Layout) (a : Args) (i : Input) (code : Word → Prop)
    (j : Fin 32) (m t : Memory) : Prop where
  selected : vacant l m = some j.val
  result : reference l a i m = ⟨(record l j.val).base,t.read64 (l.state+176),
    some (SendMessage.reference (packet l a i m))⟩
  counter : t.read64 (l.state+176) = next l m
  image : RecordImage m t (record l j.val).base a (next l m) (i.now+1000) (nonceAt (packet l a i m))
  untouched : ∀ k : Fin 32, k ≠ j → SameBytes m t (record l k.val)
  sent : ∃ n, Snapshot l a i code m n ∧ Started l a i j code n t
  nextState : Core t l (after (packet l a i m))
  text : ∀ q, code q → t.read8 q = m.read8 q

theorem allocate (h : Snapshot l a i code m n) (done : Started l a i j code n t) :
    Allocated l a i code j m t := by
  have pkt : packet l a i n = packet l a i m := congrArg (fun w => Wire.packet w i) h.wire
  have selected := h.vacant.symm.trans done.vacantSlot
  have count := done.counter.trans h.id
  refine ⟨selected,?_,count,?_,fun k ne => (h.records k).trans (done.untouched k ne),
    ⟨n,h,done⟩,pkt ▸ done.state,fun q hit => (done.text q (.inl hit)).trans (save_text h.entry.space h.save q hit)⟩
  · rw [reference,selected,count]
  · have u := done.image
    rw [h.id,pkt] at u
    exact ⟨fun k hk => (u.node k hk).trans (h.source.octet k hk),u.identifier,u.challenge,
      u.waiting,u.kind,u.purpose,u.lookup,u.expires,u.count,u.reserved,u.pairs,u.tail⟩

def Outcome (l : Layout) (a : Args) (i : Input) (code : Word → Prop) (m t : Memory) :=
  (vacant l m = none ∧ Reply.SaveFrame l code m t) ∨ ∃ j, Allocated l a i code j m t

end Discv5.RequestStart
