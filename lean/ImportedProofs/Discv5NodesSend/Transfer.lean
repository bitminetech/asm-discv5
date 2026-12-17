import ImportedProofs.Discv5NodesSend.Lease

namespace Discv5.NodesSend
open SendMessage (Layout Input)
open Discv5.Baseline
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)

variable {l : Layout} {i : Input} {m n : Memory} {rec : Record} {a : Id}
    {r : Request} {code : Address → Prop}

def recordSpan (l : Layout) (rec : Record) : Region := ⟨rec.ptr l,rec.bytes.length⟩

theorem Lease.source (d : Lease l m rec) (v : l.Valid i) :
    (recordSpan l rec).Valid ∧ ∀ q, (recordSpan l rec).Contains q → l.stateArea.Contains q := by
  have room := (d.toBorrow.grants v).2
  have bound := d.canonical.2
  have fit : (rec.ptr l).toNat + 300 ≤ 2^64 := room.1
  constructor
  · change (rec.ptr l).toNat + rec.bytes.length ≤ 2^64
    omega
  · intro q hit
    apply room.2
    refine ⟨hit.1,?_⟩
    exact Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left bound _)

theorem Lease.separate (d : Lease l m rec) (v : l.Valid i) (out : Slice l code a rec.bytes) :
    (recordSpan l rec).Disjoint ⟨atField l a.length,rec.bytes.length⟩ :=
  fun q src dst => v.stateScratch q ⟨(d.source v).2 q src,out.inside.2 q dst⟩

theorem copied (eq : readBytes n (atField l a.length) rec.bytes.length = rec.bytes) :
    ∀ j (hj : j < rec.bytes.length), n.read8 (atField l a.length + BitVec.ofNat 64 j) = rec.bytes[j] := by
  intro j hj
  rw [← Reply.read_index _ _ _ _ hj]
  exact List.getElem_of_eq eq (by rwa [readBytes_length])

end Discv5.NodesSend
