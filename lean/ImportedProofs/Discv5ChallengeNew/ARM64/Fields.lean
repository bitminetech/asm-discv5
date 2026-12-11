import ImportedProofs.Discv5ChallengeNew.ARM64.Serial

namespace Discv5.ChallengeNew.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

def BytesAt (m : Memory) (base : Word) (bytes : List Byte) : Prop :=
  ∀ i < bytes.length, m.read8 (base + BitVec.ofNat 64 i) = bytes[i]!

theorem byte_same {a b : Memory} {p : Word} (same : a.cells p = b.cells p) :
    a.read8 p = b.read8 p :=
  congrArg (fun c => match c with | some (_, value) => value | none => 0#8) same

theorem bytesAt_readBytes (m : Memory) (address : Word) (n : Nat) :
    BytesAt m address (Copy.ARM64.readBytes m address n) := by
  intro i hi
  rw [Copy.ARM64.readBytes_length] at hi
  induction n generalizing address i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [Copy.ARM64.readBytes]
    | succ i =>
      have h := ih (address + 1#64) i (by omega)
      have full : i+1 < (Copy.ARM64.readBytes m address (n+1)).length := by
        rwa [Copy.ARM64.readBytes_length]
      have index : i < (Copy.ARM64.readBytes m (address + 1#64) n).length := by
        rw [Copy.ARM64.readBytes_length]
        omega
      rw [getElem!_pos (Copy.ARM64.readBytes m address (n+1)) (i+1) full]
      change _ = (Copy.ARM64.readBytes m (address + 1#64) n)[i]
      rw [getElem!_pos (Copy.ARM64.readBytes m (address + 1#64) n) i index] at h
      rw [← h, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem BytesAt.to_copy {m : Memory} {base : Word} {bytes : List Byte} (holds : BytesAt m base bytes) :
    Copy.ARM64.readBytes m base bytes.length = bytes := by
  apply List.ext_getElem (by simp [Copy.ARM64.readBytes_length])
  intro i h1 h2
  have h := bytesAt_readBytes m base bytes.length i h1
  rw [getElem!_pos (Copy.ARM64.readBytes m base bytes.length) i h1] at h
  rw [← h, holds _ h2, getElem!_pos bytes i h2]

theorem BytesAt.combine {m : Memory} {base : Word} {left right : List Byte}
    (first : BytesAt m base left)
    (rest : BytesAt m (base + BitVec.ofNat 64 left.length) right) :
    BytesAt m base (left ++ right) := by
  intro i hi
  rw [getElem!_pos (left ++ right) i hi]
  by_cases head : i < left.length
  · rw [List.getElem_append_left head, first i head, getElem!_pos left i head]
  · have j : i - left.length < right.length := by rw [List.length_append] at hi; omega
    rw [List.getElem_append_right (by omega), ← getElem!_pos right (i-left.length) j, ← rest (i-left.length) j,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]

theorem BytesAt.transfer {a b : Memory} {base : Word} {bytes : List Byte} (holds : BytesAt a base bytes)
    (same : ∀ j < bytes.length, b.cells (base + BitVec.ofNat 64 j) = a.cells (base + BitVec.ofNat 64 j)) :
    BytesAt b base bytes :=
  fun j h => (byte_same (same j h)).trans (holds j h)

theorem wordsAt_write (m : Memory) (p : Word) (bytes : List Byte) (fit : bytes.length ≤ 2^64) :
    BytesAt (m.writeBytes p bytes) p bytes := by
  have got := bytesAt_readBytes (m.writeBytes p bytes) p bytes.length
  rwa [Copy.ARM64.read_written _ _ _ fit] at got

theorem slot_offset_in {s : State} {sha calls} (entry : Entry s sha calls) {j : Nat} (fit : j < 136) :
    (slotLoan s).Contains (challenge s + BitVec.ofNat 64 j) :=
  caller_region_contains_offset _ entry.slotValid j fit

theorem slot_offset_outside {s : State} {sha calls} (entry : Entry s sha calls)
    {j off n : Nat} (fit : j < 136) (slice : off + n ≤ 136)
    (apart : j < off ∨ off + n ≤ j) :
    ¬(regionSlice (slotLoan s) off n).Contains (challenge s + BitVec.ofNat 64 j) := by
  have bound := entry.slotValid
  change (challenge s).toNat + 136 ≤ 2^64 at bound
  by_cases empty : n = 0
  · subst n
    intro h
    exact Nat.not_lt_of_ge h.1 (by simpa [regionSlice] using h.2)
  have addr (k : Nat) (small : k < 136) :
      (challenge s + BitVec.ofNat 64 k).toNat = (challenge s).toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  intro h
  change (challenge s + BitVec.ofNat 64 off).toNat ≤ (challenge s + BitVec.ofNat 64 j).toNat ∧
    (challenge s + BitVec.ofNat 64 j).toNat < (challenge s + BitVec.ofNat 64 off).toNat + n at h
  rw [addr j fit, addr off (by omega)] at h
  omega

theorem slot_write_outside {s : State} {sha calls} (entry : Entry s sha calls) (m : Memory)
    {j off : Nat} (fit : j < 136) (bytes : List Byte) (slice : off + bytes.length ≤ 136)
    (apart : j < off ∨ off + bytes.length ≤ j) :
    (m.writeBytes (challenge s + BitVec.ofNat 64 off) bytes).cells (challenge s + BitVec.ofNat 64 j) =
      m.cells (challenge s + BitVec.ofNat 64 j) := by
  apply Copy.ARM64.writeBytes_outside
  intro hit
  exact slot_offset_outside entry fit slice apart
    (within_region (regionSlice_valid (slotLoan s) off bytes.length entry.slotValid slice) hit)

theorem append_slot {s : State} {sha calls} (entry : Entry s sha calls) {m : Memory}
    {front back : List Byte} (before : BytesAt m (challenge s) front)
    (fit : front.length + back.length ≤ 136) :
    BytesAt (m.writeBytes (challenge s + BitVec.ofNat 64 front.length) back) (challenge s) (front ++ back) := by
  apply BytesAt.combine (before.transfer _)
  · exact wordsAt_write _ _ _ (by omega)
  · intro j hj
    exact slot_write_outside entry m (by omega) back fit (.inl hj)

end Discv5.ChallengeNew.ARM64
