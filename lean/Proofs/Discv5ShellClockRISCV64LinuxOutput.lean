import Proofs.Discv5ShellClockRISCV64LinuxBody

import Proofs.Discv5ShellClockRISCV64LinuxRandomBytes
namespace Discv5.ShellClock.RISCV64.Linux

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

theorem entropy_preserves_time {p : Placement} {initial s : Machine} (e : Entry p initial)
    (r : RandomReply) (i : Nat) (timeByte : i < 8) :
    (randomWrites p (entropy (destination initial)).base r s.mem)[(p.backing (destination initial + BitVec.ofNat 64 i)).toNat]? =
        s.mem[(p.backing (destination initial + BitVec.ofNat 64 i)).toNat]? := by
  apply random_fold_outside
  rintro ⟨byte, j⟩ member
  have cell := List.mk_mem_zipIdx_iff_getElem?.mp member
  have bound := r.bytesBounded
  have inside := (List.getElem?_eq_some_iff.mp cell).1
  have entropyByte : j < 32 := by omega
  apply e.boundary.dataDistinct _ _ (Or.inr (Or.inr (entropy_in_tick e j entropyByte)))
    (Or.inr (Or.inr (firstTickWord e i timeByte)))
  intro same
  change destination initial + 8#64 + BitVec.ofNat 64 j = destination initial + BitVec.ofNat 64 i at same
  rw [BitVec.add_assoc] at same
  have offset := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp same)
  have h1 : j < 2^64 := by omega
  have h2 : 8 + j < 2^64 := by omega
  have h3 : i < 2^64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1,
    show (8#64).toNat = 8 by rfl, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3] at offset
  omega

theorem output_after_body {p : Placement} {initial s t : Machine} (e : Entry p initial)
    (now : Address) (r : RandomReply) (usable : now ≠ 0#64)
    (mem : t.mem = bodyMemory p (destination initial) now r s) :
    outputRead p t (destination initial) ⟨now, r.bytes⟩ := by
  let out := destination initial
  let stored := writeRAM s (p.backing out) 8 now
  have word := storedWord (s := s) e out now (Or.inr (firstTickWord e)) e.outputAlignment
  refine ⟨mapped_word _ _ _ ?_, ?_⟩
  · intro i fit
    have preserved := entropy_preserves_time (s := stored) e r i fit
    have byteSame : (dataView p t).byteAt (out + BitVec.ofNat 64 i) =
        (dataView p stored).byteAt (out + BitVec.ofNat 64 i) := by
      unfold dataView
      simp only
      rw [mem]
      simp only [bodyMemory, if_neg usable]
      rw [preserved]
    rw [byteSame]
    apply BitVec.eq_of_getLsbD_eq
    intro bit bound
    have get := wordBit (dataView p stored) out 8 i bit fit bound
    rw [word] at get
    simpa [BitVec.getLsbD_extractLsb', bound] using get.symm
  · intro i fit
    have byte := completeRandom_byte (s := stored) e r 0 i fit
    unfold dataView at byte ⊢
    simp only at byte ⊢
    rw [mem]
    simpa only [bodyMemory, if_neg usable] using byte

end Discv5.ShellClock.RISCV64.Linux
