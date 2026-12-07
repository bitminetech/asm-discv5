import Proofs.Discv5RequestMessageX86_64Public

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)

private theorem writes_agree (m : Mem) (changes : List (Address × BitVec 8)) (p : Address)
    (untouched : ∀ w ∈ changes, p ≠ w.1) : (applyWrites m changes).read p = m.read p := by
  induction changes generalizing m with
  | nil => rfl
  | cons w rest ih =>
    change (applyWrites (m.write w.1 w.2) rest).read p = m.read p
    rw [ih _ (fun patch found => untouched patch (List.mem_cons_of_mem _ found))]
    exact Mem.read_write_ne _ _ _ _ (untouched w List.mem_cons_self)

private theorem stable_input {s : Cpu} {changes : List (Address × BitVec 8)} (peer : PeerWrites s changes)
    {r : Region} (listed : r ∈ readRegions s) (valid : r.Valid) (off : Nat) (inside : off < r.size) :
    (applyWrites s.mem changes).read (r.base + BitVec.ofNat 64 off) =
      s.mem.read (r.base + BitVec.ofNat 64 off) := by
  apply writes_agree
  intro w member equal
  have hit := offset_in valid inside
  exact peer w member (.inr (.inl ⟨r, listed, equal ▸ hit⟩))

theorem peer_input {g : Authority} {s : Cpu} {changes : List (Address × BitVec 8)} (entry : Entry g s)
    (peer : PeerWrites s changes) :
    let updated := {s with mem := applyWrites s.mem changes}
    SamePublic s updated ∧ requestIdValue s = requestIdValue updated := by
  let updated := {s with mem := applyWrites s.mem changes}
  have reqByte (off : Nat) (fit : off < 146) :
      updated.mem.read (request s + BitVec.ofNat 64 off) = s.mem.read (request s + BitVec.ofNat 64 off) :=
    stable_input peer (show requestLoan s ∈ readRegions s by simp [readRegions])
      (entry.inputsValid _ (by simp [readRegions])) off fit
  have kind : requestType s = requestType updated := (reqByte 125 (by decide)).symm
  have count : distanceCount s = distanceCount updated := congrArg BitVec.toNat (reqByte 136 (by decide)).symm
  have id : requestIdValue s = requestIdValue updated := by
    apply Eq.symm
    apply read_word_unchanged
    intro i hi
    rw [BitVec.add_assoc, show 104#64 = BitVec.ofNat 64 104 from rfl, ← BitVec.ofNat_add]
    exact reqByte (104 + i) (by omega)
  have ctx : context s = context updated := by
    apply Eq.symm
    apply read_word_unchanged
    intro i hi
    exact stable_input peer (show stateLoan s ∈ readRegions s by simp [readRegions])
      (entry.inputsValid _ (by simp [readRegions])) i hi
  have seq : sequence s = sequence updated := by
    unfold sequence
    rw [← ctx]
    apply Eq.symm
    apply read_word_unchanged
    intro i hi
    exact stable_input peer (show sequenceLoan s ∈ readRegions s by simp [readRegions])
      (entry.inputsValid _ (by simp [readRegions])) i hi
  have link : continuation s = continuation updated := by
    apply Eq.symm
    apply read_word_unchanged
    intro i hi
    exact stable_input peer (show returnSlot s ∈ readRegions s by simp [readRegions])
      (entry.inputsValid _ (by simp [readRegions])) i hi
  have dist : requestType s ≠ 1#8 → distances s = distances updated := by
    intro other
    have enough := entry.distanceFits other
    apply List.ext_getElem
    · simp only [distance_list_len, count]
    · intro i hs ht
      have fit : i < distanceCount s := by simpa only [distance_list_len] using hs
      have live : i < distanceCount updated := by simpa only [distance_list_len] using ht
      rw [distance_list_index s i fit, distance_list_index updated i live]
      unfold distanceWord distanceAddress
      apply congrArg (BitVec.truncate 16)
      apply Eq.symm
      change updated.mem.readSize .w (request s + BitVec.ofNat 64 (140 + 2 * i)) =
        s.mem.readSize .w (request s + BitVec.ofNat 64 (140 + 2 * i))
      unfold Mem.readSize
      apply Mem.readN_congr
      intro j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact reqByte (140 + 2 * i + j) (by change j < 2 at hj; omega)
  exact ⟨⟨rfl, rfl, rfl, rfl, link, kind, fun _ => ⟨ctx, seq⟩, dist⟩, id⟩

theorem trace_disjoint {g : Authority} {s : Cpu} {trace : List Access} {changes : List (Address × BitVec 8)}
    (traceSafe : TraceGranted g s trace) (peer : PeerWrites s changes) :
    ∀ e ∈ trace, ∀ w ∈ changes,
      (∀ i < e.length, e.pc + BitVec.ofNat 64 i ≠ w.1) ∧
      (∀ a n, e.read = some (a, n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1) ∧
      (∀ a n, e.write = some (a, n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1) := by
  intro e found w member
  have grant := traceSafe e found
  refine ⟨fun i hi eq => peer w member (.inl (eq ▸ (grant.2.1 i hi).1)), ?_, ?_⟩
  · intro a n read i hi eq
    rcases (grant.2.2.1 a n read i hi).1 with input | stk | deeper | tmp
    · exact peer w member (.inr (.inl (eq ▸ input)))
    · exact peer w member (.inr (.inr ⟨stack s, by simp [writeRegions], eq ▸ stk⟩))
    · exact peer w member (.inr (.inr ⟨nested s, by simp [writeRegions], eq ▸ deeper⟩))
    · exact peer w member (.inr (.inr ⟨temporary s, by simp [writeRegions], eq ▸ tmp⟩))
  · intro a n write i hi eq
    exact peer w member (.inr (.inr (eq ▸ (grant.2.2.2 a n write i hi).1)))

end Discv5.RequestMessage.X86_64
