import Proofs.Discv5IDVerifyRISCV64HashInput
import Proofs.Discv5IDVerifyRISCV64SavedMemory

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open AES128GHASH.RV64 (octets)

private theorem outside_preimage_window {a base : Addr} {start count : Nat}
    (outside : ∀ i < 155, a ≠ base + BitVec.ofNat 64 i)
    (within : start + count ≤ 155) :
    ∀ i < count, a ≠ base + BitVec.ofNat 64 start + BitVec.ofNat 64 i := by
  intro i member
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact outside (start + i) (by omega)

theorem original_memory_through_copies {s domain challenge ephemeral destination : CPU} {observed : Addr → Prop}
    (domainCopy : PayloadWrite (entryState s) domain observed (frameSP s + 112) (s.pc - 512) 27)
    (challengeCopy : PayloadWrite domain challenge observed (frameSP s + 112 + 27) (s.reg 11) 63)
    (ephemeralCopy : PayloadWrite challenge ephemeral observed (frameSP s + 112 + 90) (s.reg 12 + 160) 33)
    (destinationCopy : PayloadWrite ephemeral destination observed (frameSP s + 112 + 123) (s.reg 13) 32)
    (a : Addr) (seen : observed a)
    (offSaves : ∀ i < 104, a ≠ frameSP s + BitVec.ofNat 64 i)
    (offPayload : ∀ i < 155, a ≠ frameSP s + 112 + BitVec.ofNat 64 i) :
    (entryState s).mem.read8 a = s.mem.read8 a ∧ domain.mem.read8 a = s.mem.read8 a ∧
    challenge.mem.read8 a = s.mem.read8 a ∧ ephemeral.mem.read8 a = s.mem.read8 a ∧
      destination.mem.read8 a = s.mem.read8 a := by
  have prologue := saved_frame_keeps s a offSaves
  have first := (domainCopy.frame a seen (fun i fit => offPayload i (by omega))).trans prologue
  have second := (challengeCopy.frame a seen
    (outside_preimage_window (start := 27) offPayload (by decide))).trans first
  have third := (ephemeralCopy.frame a seen
    (outside_preimage_window (start := 90) offPayload (by decide))).trans second
  have fourth := (destinationCopy.frame a seen
    (outside_preimage_window (start := 123) offPayload (by decide))).trans third
  exact ⟨prologue, first, second, third, fourth⟩


theorem saved_memory_through_copies {s domain challenge ephemeral destination : CPU} {observed : Addr → Prop}
    (visible : ∀ i < 104, observed (frameSP s + BitVec.ofNat 64 i))
    (domainCopy : PayloadWrite (entryState s) domain observed (frameSP s + 112) (s.pc - 512) 27)
    (challengeCopy : PayloadWrite domain challenge observed (frameSP s + 112 + 27) (s.reg 11) 63)
    (ephemeralCopy : PayloadWrite challenge ephemeral observed (frameSP s + 112 + 90) (s.reg 12 + 160) 33)
    (destinationCopy : PayloadWrite ephemeral destination observed (frameSP s + 112 + 123) (s.reg 13) 32) :
    ∀ i < 104, destination.mem.read8 (frameSP s + BitVec.ofNat 64 i) =
      (entryState s).mem.read8 (frameSP s + BitVec.ofNat 64 i) := by
  intro i fit
  let a := frameSP s + BitVec.ofNat 64 i
  have outside : ∀ j < 155, a ≠ frameSP s + 112 + BitVec.ofNat 64 j := by
    intro j within equal
    change frameSP s + BitVec.ofNat 64 i = frameSP s + 112#64 + BitVec.ofNat 64 j at equal
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at equal
    have offsets := congrArg (fun p : Addr => (p - frameSP s).toNat) equal
    dsimp only at offsets
    rw [BitVec.add_comm (frameSP s), BitVec.add_sub_cancel, BitVec.add_comm (frameSP s),
      BitVec.add_sub_cancel, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at offsets
    rw [Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : 112 + j < 2^64)]
      at offsets
    omega
  have seen := visible i fit
  have first := domainCopy.frame a seen (fun j bound => outside j (by omega))
  have second := challengeCopy.frame a seen (outside_preimage_window (start := 27) outside (by decide))
  have third := ephemeralCopy.frame a seen (outside_preimage_window (start := 90) outside (by decide))
  have fourth := destinationCopy.frame a seen (outside_preimage_window (start := 123) outside (by decide))
  exact fourth.trans (third.trans (second.trans first))

open Discv5.Hash.RISCV64 (wrapperStack wrapperFrame)

theorem saved_memory_through_hash {initial destination hashed child : CPU}
    (stack : child.reg 2 = frameSP initial)
    (digest : child.reg 12 = frameSP initial + 272#64)
    (low : 928 ≤ (frameSP initial).toNat)
    (high : (frameSP initial).toNat + 304 ≤ 2^64)
    (copied : ∀ i < 104, destination.mem.read8 (frameSP initial + BitVec.ofNat 64 i) =
      (entryState initial).mem.read8 (frameSP initial + BitVec.ofNat 64 i))
    (framed : ∀ a, ¬(wrapperStack child).Contains a →
      ¬(Crypto.Baseline.Region.mk (wrapperFrame child - 480#64) 480).Contains a →
      ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains a →
      hashed.mem.read8 a = destination.mem.read8 a) :
    ∀ i < 104, hashed.mem.read8 (frameSP initial + BitVec.ofNat 64 i) =
      (entryState initial).mem.read8 (frameSP initial + BitVec.ofNat 64 i) := by
  intro i fit
  have saveAddress : (frameSP initial + BitVec.ofNat 64 i).toNat = (frameSP initial).toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : (frameSP initial).toNat + i < 2^64)]
  have wrapperAddress : (wrapperFrame child).toNat = (frameSP initial).toNat - 448 := by
    rw [wrapperFrame, stack]
    bv_omega
  have shaAddress : (wrapperFrame child - 480#64).toNat = (frameSP initial).toNat - 928 := by
    bv_omega
  have digestAddress : (child.reg 12).toNat = (frameSP initial).toNat + 272 := by
    rw [digest]
    bv_omega
  apply Eq.trans (framed _ ?_ ?_ ?_) (copied i fit)
  · simp only [wrapperStack, Crypto.Baseline.Region.Contains, saveAddress, wrapperAddress]
    omega
  · simp only [Crypto.Baseline.Region.Contains, saveAddress, shaAddress]
    omega
  · simp only [Crypto.Baseline.Region.Contains, saveAddress, digestAddress]
    omega


theorem bytes_of_read8 {before after : Arm64.Memory} {p : Addr} {length : Nat}
    (same : ∀ i < length, after.read8 (p + BitVec.ofNat 64 i) = before.read8 (p + BitVec.ofNat 64 i)) :
    octets after p length = octets before p length := by
  apply List.ext_getElem
  · simp [octets]
  · intro i valid _
    have inside : i < length := by simpa [octets] using valid
    simp [octets, same i inside]

def domainBytes (s : CPU) : Addr → Prop :=
  fun a => ∃ i < 27, a = s.pc - 512 + BitVec.ofNat 64 i

def preimageInputs (s : CPU) : Addr → Prop :=
  fun a => domainBytes s a ∨
    (∃ i < 63, a = s.reg 11 + BitVec.ofNat 64 i) ∨
    (∃ i < 33, a = s.reg 12 + 160 + BitVec.ofNat 64 i) ∨
    (∃ i < 32, a = s.reg 13 + BitVec.ofNat 64 i)

theorem copied_preimage {s domain challenge ephemeral destination : CPU} {observed : Addr → Prop}
    (sequence : CopySequence s domain challenge ephemeral destination) (linked : LinkLayout)
    (domainLoaded : octets s.mem (s.pc - 512) 27 = "discovery v5 identity proof".toUTF8.data.toList)
    (payloadObserved : ∀ i < 155, observed (frameSP s + 112 + BitVec.ofNat 64 i))
    (visible : ∀ a, preimageInputs s a → observed a)
    (offSaves : ∀ a, preimageInputs s a → ∀ i < 104, a ≠ frameSP s + BitVec.ofNat 64 i)
    (offPayload : ∀ a, preimageInputs s a → ∀ i < 155, a ≠ frameSP s + 112 + BitVec.ofNat 64 i)
    (domainCopy : PayloadWrite (entryState s) domain observed (frameSP s + 112) (s.pc - 512) 27)
    (challengeCopy : PayloadWrite domain challenge observed (frameSP s + 112 + 27) (s.reg 11) 63)
    (ephemeralCopy : PayloadWrite challenge ephemeral observed (frameSP s + 112 + 90) (s.reg 12 + 160) 33)
    (destinationCopy : PayloadWrite ephemeral destination observed (frameSP s + 112 + 123) (s.reg 13) 32) :
    let child := hashEntry linked (Edge.digest.prepare destination)
    (Discv5.Hash.RISCV64.hashMessage child).bytes = (inputs s).preimage ∧ child.reg 13 = 0 := by
  have same (a : Addr) (inside : preimageInputs s a) :=
    original_memory_through_copies domainCopy challengeCopy ephemeralCopy destinationCopy
      a (visible a inside) (offSaves a inside) (offPayload a inside)
  refine hash_preimage_from_copies sequence linked ?_ ?_ ?_ ?_ payloadObserved
    domainCopy challengeCopy ephemeralCopy destinationCopy
  · exact (bytes_of_read8 (fun i fit => (same _ (.inl ⟨i, fit, rfl⟩)).1)).trans domainLoaded
  · exact bytes_of_read8 (fun i fit => (same _ (.inr (.inl ⟨i, fit, rfl⟩))).2.1)
  · exact bytes_of_read8 (fun i fit => (same _ (.inr (.inr (.inl ⟨i, fit, rfl⟩)))).2.2.1)
  · exact bytes_of_read8 (fun i fit => (same _ (.inr (.inr (.inr ⟨i, fit, rfl⟩)))).2.2.2.1)

def verifierInputs (s : CPU) (a : Addr) : Prop :=
  (∃ i < 33, a = s.reg 10 + BitVec.ofNat 64 i) ∨
    (∃ i < 64, a = s.reg 12 + 96#64 + BitVec.ofNat 64 i)

theorem verifier_bytes_through_hash {initial domain challenge ephemeral destination hashed child : CPU}
    {observed : Addr → Prop}
    (visible : ∀ a, verifierInputs initial a → observed a)
    (offSaves : ∀ a, verifierInputs initial a → ∀ i < 104, a ≠ frameSP initial + BitVec.ofNat 64 i)
    (offPayload : ∀ a, verifierInputs initial a → ∀ i < 155, a ≠ frameSP initial + 112 + BitVec.ofNat 64 i)
    (offHash : ∀ a, verifierInputs initial a → ¬(wrapperStack child).Contains a ∧
      ¬(Crypto.Baseline.Region.mk (wrapperFrame child - 480#64) 480).Contains a ∧
      ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains a)
    (domainCopy : PayloadWrite (entryState initial) domain observed (frameSP initial + 112) (initial.pc - 512) 27)
    (challengeCopy : PayloadWrite domain challenge observed (frameSP initial + 112 + 27) (initial.reg 11) 63)
    (ephemeralCopy : PayloadWrite challenge ephemeral observed (frameSP initial + 112 + 90) (initial.reg 12 + 160) 33)
    (destinationCopy : PayloadWrite ephemeral destination observed (frameSP initial + 112 + 123) (initial.reg 13) 32)
    (hashFrame : ∀ a, ¬(wrapperStack child).Contains a →
      ¬(Crypto.Baseline.Region.mk (wrapperFrame child - 480#64) 480).Contains a →
      ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains a →
      hashed.mem.read8 a = destination.mem.read8 a) :
    octets hashed.mem (initial.reg 10) 33 = octets initial.mem (initial.reg 10) 33 ∧
      octets hashed.mem (initial.reg 12 + 96#64) 64 = octets initial.mem (initial.reg 12 + 96#64) 64 := by
  have original (a : Addr) (input : verifierInputs initial a) : hashed.mem.read8 a = initial.mem.read8 a := by
    obtain ⟨offWrapper, offSHA, offDigest⟩ := offHash a input
    have throughCopies := original_memory_through_copies domainCopy challengeCopy ephemeralCopy destinationCopy
      a (visible a input) (offSaves a input) (offPayload a input)
    exact (hashFrame a offWrapper offSHA offDigest).trans throughCopies.2.2.2.2
  exact ⟨bytes_of_read8 (fun i within => original _ (.inl ⟨i, within, rfl⟩)),
    bytes_of_read8 (fun i within => original _ (.inr ⟨i, within, rfl⟩))⟩

end Discv5.IDVerify.RISCV64
