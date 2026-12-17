import ImportedProofs.Discv5OnPong.Below
import ImportedProofs.Discv5OnPong.Index
import ImportedProofs.Discv5OnNodes.Facts

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open LookupAdvance (Unchanged lookupArea lookup_inside)
open OnPong (bytesAt readId row row_same input_id unchanged_scratch)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n : Memory}
  {q : Word} {k j : Nat}

def requestAddress (l : Layout) (i : Input) :=
  ((matched i).map fun j => (record l j).base).getD 0

theorem record_address (h : Selected i) :
    requestAddress l i = (record l (indexOf i)).base := by
  rw [requestAddress,(accepted h).2.2.2]
  rfl

structure DetailAt (m : Memory) (q : Word) (x : Slot) : Prop where
  purpose : m.read8 (q+126) = x.purpose
  index : m.read8 (q+127) = x.index
  seen : m.read8 (q+137) = x.seen
  total : m.read8 (q+138) = x.total

structure Routing (l : Layout) (i : Input) (m : Memory) : Prop where
  slots : ∀ j < 32, Agrees (row m (record l j).base) (i.requests j)
  details : ∀ j < 32, DetailAt m (record l j).base (i.detail j)
  valid : ∀ j < 32, (i.requests j).marker ≠ 0 → (i.requests j).kind = 3 →
    (i.detail j).purpose = 1 → (i.detail j).index.toNat < 4
  flags : ∀ k : Fin 4, m.read64 ((lookupArea l k).base+32) = i.active k.val

structure Supplied (l : Layout) (i : Input) (d : SendMessage.Input) (m : Memory) : Prop where
  valid : l.Valid d
  data : Core m l d
  decoded : Decoded m l i.query
  routing : Routing l i m
  size : (m.read64 (l.scratch.base+72)).toNat = i.id.length
  bounded : i.id.length ≤ 8
  id : i.id.length = 8 → readId l m = i.id
  sender : SameId (bytesAt m (l.scratch.base+176)) i.sender
  source : SameId (bytesAt m (l.scratch.base+32)) i.source
  clock : d.now = i.now
  widths : ∀ xs, entries i.query = some xs →
    EncodedTail (counts l i.query m) (start i.query) (xs.map subtreeRecords)

theorem Routing.keep (h : Routing l i m) (v : l.Valid d) (same : SameBytes m n l.stateArea) :
    Routing l i n := by
  have slot (j : Nat) (hj : j < 32) := same.inside (record_inside v hj)
  refine ⟨fun j hj => row_same (h.slots j hj) (slot j hj),?_,h.valid,?_⟩
  · intro j hj
    have eq := slot j hj
    have src := h.details j hj
    exact ⟨(eq.octet 126 (by change 126 < 152; decide)).trans src.purpose,
      (eq.octet 127 (by change 127 < 152; decide)).trans src.index,
      (eq.octet 137 (by change 137 < 152; decide)).trans src.seen,
      (eq.octet 138 (by change 138 < 152; decide)).trans src.total⟩
  · intro k
    have row := same.inside (lookup_inside v k)
    exact (row.word 32 (by change 32+8 ≤ 1848; decide)).trans (h.flags k)

theorem Selected.lookup_bound (h : Selected i) (r : Routing l i m) (tag : (chosen i).purpose = 1) :
    (chosen i).index.toNat < 4 := by
  obtain ⟨bound,used,kind,_⟩ := matched_valid (accepted h).2.2.2
  exact r.valid _ bound used kind tag

theorem Selected.lookup_valid (h : Selected i) (r : Routing l i m) (ok : selected i = some k) :
    k < 4 ∧ i.active k ≠ 0 := by
  unfold selected selectLookup at ok
  split at ok
  · rename_i active
    cases ok
    exact ⟨h.lookup_bound r active.1,active.2⟩
  · contradiction

end Discv5.OnNodes
