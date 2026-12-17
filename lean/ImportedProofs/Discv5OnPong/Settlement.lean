import ImportedProofs.Discv5OnPong.Freed

namespace Discv5.OnPong
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open NodesSend (selectorAt)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {q : Word} {k j : Nat}

open Reference.MsgField (EncodedTail recordAddress)
open Copy.ARM64 (readBytes readBytes_length)

variable {a : Query} {x : Item}

open LookupAdvance (Unchanged lookupArea)
open RequestEnd (nodeAreaAt node_inside)

variable {code : Address → Prop}

open RequestEnd (Writes)
open SendMessage (queueUsed)

def Published (l : Layout) (i : Input) (d : SendMessage.Input)
    (o : Observation) (m : Memory) :=
  let dst := (slot l d).base
  (∀ k < 16, m.read8 (dst+BitVec.ofNat 64 k) = (reserved d).byte k) ∧
  m.read64 (dst+16) = o.port ∧ m.read64 (dst+24) = o.family ∧
  (∀ k, (hk : k < o.bytes.length) →
    m.read8 (dst+BitVec.ofNat 64 (32+k)) = o.bytes[k]) ∧
  (∀ k, o.bytes.length ≤ k → k < 16 → m.read8 (dst+BitVec.ofNat 64 (32+k)) = 0) ∧
  ∀ k < 32, m.read8 (dst+BitVec.ofNat 64 (48+k)) = i.sender k

inductive Publication (l : Layout) (i : Input) (d : SendMessage.Input) (m n : Memory) : Prop where
  | skipped (none : publish i.query d.capacity d.used = Option.none) (frame : Unchanged l m n)
  | sent (o : Observation) (valid : observation i.query = some o)
      (update : Changed l d m n) (output : Published l i d o n)

theorem Publication.supplied (p : Publication l i d m n) (old : Supplied l i d m) :
    Supplied l i (after i d) n := by
  cases p with
  | skipped eq frame => rw [after,eq]; exact old.keep frame
  | sent o h changed _ => exact changed.update old h

theorem Publication.next (p : Publication l i d m n) (old : Supplied l i d m)
    (space : Space l d (reserve l code)) (hit : matched i = some j) :
    ∃ r, RequestEnd.Before l (ending l i (after i d) j) (fun _ => after i d)
      (after i d) (borrow l code) r n :=
  retire_before (p.supplied old) (space_after space i) hit

structure Closed (l : Layout) (i : Input) (d : SendMessage.Input) (j : Nat) (m n : Memory) : Prop where
  processed : ∃ u, Publication l i d m u ∧ Writes l u n (retireStores l i j)

theorem Closed.keep (h : Closed l i d j m n) (eq : Unchanged l n t) : Closed l i d j m t := by
  obtain ⟨u,publication,w⟩ := h.processed
  exact ⟨u,publication,w.keep eq⟩

theorem Closed.details (h : Closed l i d j m n) (old : Supplied l i d m)
    (hit : matched i = some j) :
    ∃ u, Supplied l i (after i d) u ∧ Retired l i (after i d) j u n := by
  obtain ⟨u,pub,w⟩ := h.processed
  exact ⟨u,pub.supplied old,valid_after old.valid i,(matched_valid hit).1,w⟩

structure Searchable (l : Layout) (i : Input) (j : Nat) (n : Memory) : Prop where
  ptr : n.read64 (l.scratch.base+8) = l.state
  needle : SameId (bytesAt n (record l j).base) (i.requests j).nodeId
  peers : ∀ k < NodeFind.slotCount, n.read8 (member l k+104) = (i.nodes k).marker ∧
    SameId (bytesAt n (member l k)) (i.nodes k).identifier
  sequence : ∀ k < NodeFind.slotCount, n.read64 (member l k+112) = i.stored k

theorem Closed.searchable (h : Closed l i d j m n) (old : Supplied l i d m)
    (hit : matched i = some j) : Searchable l i j n := by
  obtain ⟨u,ready,w⟩ := h.details old hit
  have r := ready.routing
  refine ⟨(w.core ready.data).state,
    fun b hb => (w.request_id b hb).trans ((r.slots j w.bound).peer b hb),?_,
    fun a ha => (w.sequence ha).trans (r.stored a ha)⟩
  intro a ha
  exact ⟨(w.marker ha).trans (r.peers a ha).marker,
    fun b hb => ((w.first ha).octet b (by change b < 104; omega)).trans ((r.peers a ha).id b hb)⟩

theorem Closed.start {seq : Word} (h : Closed l i d j m n) (old : Supplied l i d m)
    (s : Space (sendLayout l) d (borrow l code)) (ok : accept i = some (seq,j))
    (update : refresh i seq j = some k) :
    RequestStart.EntryData (sendLayout l) (ask l k) (after i d) (borrow l code) n := by
  obtain ⟨u,ready,w⟩ := h.details old (accepted_match ok).2.2
  have bound := (refresh_valid update).1
  exact member_start (space_after s i) bound (w.core ready.data)
    (same_node (ready.routing.destination seq j ok k update) (w.first bound))

def Result (l : Layout) (i : Input) (d : SendMessage.Input) (code : Word → Prop) (m n : Memory) :=
  match reference i d.capacity d.used with
  | none => Unchanged l m n
  | some plan => plan.endpoint = publish i.query d.capacity d.used ∧
    match plan.update with
    | none => Closed l i d plan.request m n
    | some k => ∃ u r, Closed l i d plan.request m u ∧
      RequestStart.Allocated (sendLayout l) (ask l k) (after i d) (borrow l code) r u n

theorem rejected (bad : accept i = none) (h : Unchanged l m n) : Result l i d code m n := by
  rw [Result,reference,bad]
  exact h

theorem finished {seq : Word} (ok : accept i = some (seq,j)) (skip : refresh i seq j = none)
    (h : Closed l i d j m n) : Result l i d code m n := by
  simp only [Result,reference,ok,bind,Option.bind,skip]
  exact ⟨trivial,h⟩

theorem refreshed {seq : Word} (old : Supplied l i d m) (h : Closed l i d j m n)
    (ok : accept i = some (seq,j)) (update : refresh i seq j = some k)
    (run : RequestStart.Outcome (sendLayout l) (ask l k) (after i d) (borrow l code) n t) :
    Result l i d code m t := by
  simp only [Result,reference,ok,bind,Option.bind,update]
  refine ⟨trivial,?_⟩
  rcases run with ⟨no,_⟩ | ⟨r,entry⟩
  · obtain ⟨_,_,w⟩ := h.details old (accepted_match ok).2.2
    exact False.elim (w.not_full no)
  exact ⟨n,r,h,entry⟩

end Discv5.OnPong
