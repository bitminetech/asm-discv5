import Proofs.Discv5RequestMessageARM64Public

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

private theorem write_cells_agree (m : Memory) (changes : List (Address × BitVec 8)) (a : Address)
    (untouched : ∀ w ∈ changes, a ≠ w.1) : (applyWrites m changes).cells a = m.cells a := by
  induction changes generalizing m with
  | nil => rfl
  | cons w rest ih =>
    change (applyWrites (m.write8 w.1 w.2) rest).cells a = m.cells a
    rw [ih _ (fun change seen => untouched change (List.mem_cons_of_mem _ seen))]
    simp only [Memory.write8, if_neg (untouched w List.mem_cons_self)]

private theorem stable_input {s : State} {changes : List (Address × BitVec 8)} (peer : PeerWrites s changes)
    {r : Region} (listed : r ∈ readRegions s) (valid : r.Valid) (off : Nat) (inside : off < r.size) :
    (applyWrites s.mem changes).read8 (r.base + BitVec.ofNat 64 off) =
      s.mem.read8 (r.base + BitVec.ofNat 64 off) := by
  unfold Memory.read8
  rw [write_cells_agree _ _ _]
  intro w member equal
  have hit := in_readRegions listed (offset_in valid inside)
  exact peer w member (.inr (.inl (equal ▸ hit)))

theorem peer_input {s : State} {changes : List (Address × BitVec 8)} (entry : Entry s)
    (peer : PeerWrites s changes) :
    let updated := s.setMem (applyWrites s.mem changes)
    SamePublic s updated ∧ requestIdValue s = requestIdValue updated := by
  let updated := s.setMem (applyWrites s.mem changes)
  have reqByte (off : Nat) (fit : off < 146) :
      updated.mem.read8 (request s + BitVec.ofNat 64 off) = s.mem.read8 (request s + BitVec.ofNat 64 off) :=
    stable_input peer (show requestLoan s ∈ readRegions s by simp [readRegions]) entry.requestValid off fit
  have kind : requestType s = requestType updated := (reqByte 125 (by decide)).symm
  have count : distanceCount s = distanceCount updated := congrArg BitVec.toNat (reqByte 136 (by decide)).symm
  have id : requestIdValue s = requestIdValue updated := by
    apply Eq.symm
    apply word_agrees
    intro i hi
    rw [BitVec.add_assoc, show 104#64 = BitVec.ofNat 64 104 from rfl, ← BitVec.ofNat_add]
    exact reqByte (104 + i) (by omega)
  have ctx : context s = context updated := by
    apply Eq.symm
    apply word_agrees
    intro i hi
    exact stable_input peer (show stateLoan s ∈ readRegions s by simp [readRegions]) entry.stateValid i hi
  have seq : sequence s = sequence updated := by
    unfold sequence
    rw [← ctx]
    apply Eq.symm
    apply word_agrees
    intro i hi
    exact stable_input peer (show sequenceLoan s ∈ readRegions s by simp [readRegions]) entry.sequenceValid i hi
  have dist : requestType s ≠ 1#8 → distances s = distances updated := by
    intro other
    have enough := entry.distanceFits other
    apply List.ext_getElem
    · simp only [distance_list_len, count]
    · intro i hs ht
      have valid : i < distanceCount s := by simpa only [distance_list_len] using hs
      have after : i < distanceCount updated := by simpa only [distance_list_len] using ht
      rw [distance_list_index s i valid, distance_list_index updated i after]
      unfold distanceWord distanceAddress
      change s.mem.read16 (request s + BitVec.ofNat 64 (140 + 2 * i)) =
        updated.mem.read16 (request s + BitVec.ofNat 64 (140 + 2 * i))
      apply Eq.symm
      apply half_agrees
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact reqByte (140 + 2 * i + j) (by omega)
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, kind, fun _ => ⟨ctx, seq⟩, dist⟩, id⟩

theorem trace_disjoint {s : State} {trace : List Access} {changes : List (Address × BitVec 8)}
    (traceSafe : TraceGranted s trace) (peer : PeerWrites s changes) :
    ∀ e ∈ trace, ∀ w ∈ changes,
      (∀ i < 4, e.pc + BitVec.ofNat 64 i ≠ w.1) ∧
      (∀ a n, e.read = some (a, n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1) ∧
      (∀ a n, e.write = some (a, n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1) := by
  intro e found w member
  have grant := traceSafe e found
  refine ⟨fun i hi eq => peer w member (.inl (eq ▸ grant.2.1 i hi)), ?_, ?_⟩
  · intro a n read i hi eq
    rcases (grant.2.2.1 a n read i hi).1 with input | frame | temp
    · exact peer w member (.inr (.inl (eq ▸ input)))
    · rcases frame with main | nested
      · exact peer w member (.inr (.inr (.inl (eq ▸ main))))
      · exact peer w member (.inr (.inr (.inr (.inl (eq ▸ nested)))))
    · exact peer w member (.inr (.inr (.inr (.inr (.inl (eq ▸ temp))))))
  · intro a n write i hi eq
    exact peer w member (.inr (.inr (eq ▸ (grant.2.2.2 a n write i hi).1)))

end Discv5.RequestMessage.ARM64
