import ImportedProofs.Discv5LookupStart.Material

namespace Discv5.LookupStart
open RequestDispatch
open SendMessage (Layout Within offset_within)
open Crypto.Baseline (Address Region)
open LookupAdvance (Identified Peers StateAt LookupEdit lookupArea candidateArea lookup_inside)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input}
  {m t : Memory} {n : Nat} {k : Fin 4} {code : Address → Prop} {r : Region}

/-- A nested call may use both the child stack and the advance frame. -/
def Mutation (l : Layout) (r : Region) (m t : Memory) :=
  ∀ q, Reply.Data l q → ¬ r.Contains q → t.read8 q = m.read8 q

theorem Mutation.preserved (e : Mutation l r m t) (sub : Within r (lookupArea l k))
    (s : StateAt l d code i.free m) (table : Table l i book m) :
    StateAt l d code i.free t ∧ Table l i book t := by
  classical
  let u : Memory := { t with cells := fun q => if Reply.Data l q then m.cells q else t.cells q }
  have same : LookupAdvance.Unchanged l m u := by
    intro q hit
    apply Crypto.ARM64.Imported.read8_of_cell
    simp only [u,if_pos hit]
  have edit : LookupEdit l code k u t := by
    constructor
    intro q _ _ miss
    by_cases hit : Reply.Data l q
    · exact (e q hit (fun b => miss (sub.2 q b))).trans (same q hit).symm
    · apply Crypto.ARM64.Imported.read8_of_cell
      simp only [u,if_neg hit]
  exact ⟨edit.preserved (same.next s),(table.same s.space.valid same).edit s.space edit⟩

def updates (l : Layout) (k : Fin 4) := atOffset (lookupArea l k) 48 1800

theorem Scanned.insert (h : Scanned l i book d code k n m) (entries : Filled l i k (n+1) t)
    (e : Mutation l (updates l k) m t) : Scanned l i book d code k (n+1) t := by
  have sub := lookup_inside h.state.space.valid k
  have fit : 48+1800 ≤ (lookupArea l k).bytes := Nat.le_refl _
  have area : Within (updates l k) (lookupArea l k) := offset_within sub.1 fit (by decide)
  obtain ⟨state,table⟩ := e.preserved area h.state h.table
  have front : Within (atOffset (lookupArea l k) 0 48) (lookupArea l k) :=
    offset_within sub.1 (by change 0+48 ≤ 1848; decide) (by decide)
  have apart : (atOffset (lookupArea l k) 0 48).Disjoint (updates l k) :=
    SendMessage.offsets_apart sub.1 (by decide) fit (by decide) (by decide)
  have prefixBytes : SameBytes m t (atOffset (lookupArea l k) 0 48) :=
    ⟨front.1,fun q b => e q (.inl (sub.2 q (front.2 q b))) fun bad => apart q ⟨b,bad⟩⟩
  have live := prefixBytes.word 32 (by change 32+8 ≤ 48; decide)
  have found := prefixBytes.word 40 (by change 40+8 ≤ 48; decide)
  simp only [atOffset,BitVec.add_zero] at live found
  refine ⟨h.hit,state,table,?_,live.trans h.live,found.trans h.found,entries⟩
  intro j hj
  have b := prefixBytes.octet j (by change j < 48; omega)
  simp only [atOffset,BitVec.add_zero] at b
  exact b.trans (h.target j hj)

end Discv5.LookupStart
