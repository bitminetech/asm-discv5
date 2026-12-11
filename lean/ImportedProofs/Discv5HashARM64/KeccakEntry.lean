import ImportedProofs.Discv5HashARM64.CopyAuthority
import ImportedProofs.Discv5HashARM64.KeccakActual

namespace Discv5.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (wordAddress)
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)

def digestRegion (s : State) : Region := ⟨digestAddress s, 32⟩
def keccakImage (base : Address) : Region := ⟨base, 0x5c0 + 8 * ROUNDS⟩

structure KeccakResources (base : Address) (s : State) : Prop where
  stackRead : ∀ p, (stackOwned s).Contains p → s.mem.canRead p 1 = true
  digestValid : (digestRegion s).Valid
  digestAligned : (digestAddress s).toNat % 8 = 0
  digestSeparate : (digestRegion s).Disjoint (stackOwned s)
  digestImage : (digestRegion s).Disjoint (keccakImage base)
  digestWrite : ∀ p, (digestRegion s).Contains p → s.mem.canWrite p 1 = true
  imageValid : (keccakImage base).Valid
  imageSeparate : (keccakImage base).Disjoint (stackOwned s)
  imageRead : ∀ p, (keccakImage base).Contains p → s.mem.canRead p 1 = true
  loaded : (Crypto.Keccak256.ARM64.program base).CodeLoaded s.mem
  constants : ∀ i : Fin ROUNDS,
    s.mem.read64 (wordAddress (base + 0x5c0#64) i.val) = RC[i].toBitVec

private theorem keccak_code_bytes (base : Address) : (Crypto.Keccak256.ARM64.program base).code.length = 0x5bc := by
  change (Crypto.Keccak256.ARM64.program 0#64).code.length = 0x5bc
  decide +kernel

set_option maxRecDepth 32768 in
theorem keccak_entry {base target sha keccak : Address} {calls : CallWords} {s copied : State}
    {events : List Discv5.Copy.ARM64.Observation}
    (entry : RawCopyEntry base target calls s)
    (resources : KeccakResources keccak s)
    (done : Discv5.Copy.ARM64.Completed (copyState s target) copied events)
    (selected : selector s ≠ 0#64) :
    let child := digestChild s copied sha keccak
    Crypto.Keccak256.ARM64.MemoryEntry keccak child (message s) 328 (actualAuthority child.mem) ∧
      (Crypto.Keccak256.ARM64.program keccak).CodeLoaded child.mem := by
  let child := digestChild s copied sha keccak
  obtain ⟨pc, sp, inputReg, digestReg, mem, status⟩ :=
    digest_child_registers (copy_return_registers entry done) sha keccak
  change child.readReg64 .x0 = stackInputAddress s at inputReg
  change child.readReg64 .x1 = digestAddress s at digestReg
  have frame : Crypto.Keccak256.ARM64.frameBase child = s.sp - BitVec.ofNat 64 832 := by
    unfold Crypto.Keccak256.ARM64.frameBase
    rw [sp]
    change (s.sp - 432#64) - 400#64 = _
    rw [BitVec.sub_sub]
    rfl
  have ⟨inputValid, inputOwned⟩ := stack_spot entry.stack 432 328 (by decide) (by decide)
  have ⟨frameValid, frameOwned⟩ := stack_spot entry.stack 832 400 (by decide) (by decide)
  have frameInput : (⟨s.sp - BitVec.ofNat 64 832, 400⟩ : Region).Disjoint (localRegion s) := by
    intro p both
    obtain ⟨⟨_, frameEnd⟩, ⟨inputStart, _⟩⟩ := both
    change p.toNat < (s.sp - BitVec.ofNat 64 832).toNat + 400 at frameEnd
    change (s.sp - BitVec.ofNat 64 432).toNat ≤ p.toNat at inputStart
    rw [stack_address entry.stack 832 (by decide)] at frameEnd
    rw [stack_address entry.stack 432 (by decide)] at inputStart
    have := entry.stack.reserve
    omega
  have imageCells : CellsOnRange child.mem s.mem keccak (keccakImage keccak).bytes := by
    intro i fit
    rw [mem]
    apply copy_exterior entry done
    intro inside
    exact resources.imageSeparate _ ⟨caller_region_contains_offset _ resources.imageValid i fit, inside⟩
  have loaded : (Crypto.Keccak256.ARM64.program keccak).CodeLoaded child.mem := by
    apply native_image_preserved resources.loaded
    intro i fit
    apply imageCells
    rw [keccak_code_bytes] at fit
    change i < 0x5c0 + 8 * ROUNDS
    omega
  obtain ⟨codeAligned, _, code⟩ := codeLoaded_iff.mp loaded
  have codeExec (i : Nat) (fit : i < (Crypto.Keccak256.ARM64.program keccak).code.length) :
      child.mem.canExec (keccak + BitVec.ofNat 64 i) 1 = true := by
    obtain ⟨_, perm, _⟩ := code i fit
    change child.mem.perm (keccak + BitVec.ofNat 64 i) = some Perm.rx at perm
    simp [Memory.canExec, Memory.allPerm, perm, Perm.rx]
  have constants (i : Fin ROUNDS) :
      child.mem.read64 (wordAddress (keccak + 0x5c0#64) i.val) = RC[i].toBitVec := by
    apply Eq.trans (read64_eq_of_cells _ ?_) (resources.constants i)
    intro j
    simp only [wordAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply imageCells
    change 0x5c0 + 8*i.val+j.val < 0x5c0 + 8 * ROUNDS
    have := i.isLt
    have := j.isLt
    omega
  refine ⟨⟨?_, codeExec, codeAligned, fun i fit => (code i fit).1, constants, ?_, ?_, ?_, ?_, ?_⟩, loaded⟩
  · have memory : Crypto.Keccak256.ARM64.callMemory keccak child 328 =
        ⟨localRegion s, digestRegion s, ⟨s.sp - BitVec.ofNat 64 832, 400⟩, keccakImage keccak⟩ := by
      simp only [Crypto.Keccak256.ARM64.callMemory, localRegion, digestRegion, keccakImage, inputReg, digestReg, frame]
    rw [memory]
    have fits := entry.limit
    change count s ≤ 304 at fits
    refine ⟨?_, by change 328 < 2^64; decide, by change 328 ≤ 328; decide, inputValid, resources.digestValid, frameValid,
      resources.imageValid, ?_, resources.digestAligned, ?_, ?_, resources.digestImage, frameInput, ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · apply stackInput_wellFormed
      simpa [input, count] using fits
    · have aligned := stack_16 entry.stack 432 (by decide) (by decide)
      change (s.sp - BitVec.ofNat 64 432).toNat % 8 = 0
      have reduced := congrArg (· % 8) aligned
      change (s.sp - BitVec.ofNat 64 432).toNat % 16 % 8 = 0 at reduced
      rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16)] at reduced
      exact reduced
    · exact fun p both => resources.digestSeparate p ⟨both.1, inputOwned p both.2⟩
    · exact fun p both => resources.digestSeparate p ⟨both.1, frameOwned p both.2⟩
    · exact fun p both => resources.imageSeparate p ⟨both.2, frameOwned p both.1⟩
    · intro p inside
      change child.mem.canRead p 1 = true
      rw [mem]
      exact after_copy_readable entry done (resources.stackRead p (inputOwned p inside))
    · intro p inside
      change child.mem.canRead p 1 = true
      rw [mem]
      exact after_copy_readable entry done (resources.stackRead p (frameOwned p inside))
    · intro p inside
      change child.mem.canRead p 1 = true
      rw [mem]
      exact after_copy_readable entry done (resources.imageRead p inside)
    · intro p inside
      change child.mem.canWrite p 1 = true
      rw [mem]
      exact after_copy_writable entry done (entry.stack.writable p (frameOwned p inside))
    · intro p inside
      change child.mem.canWrite p 1 = true
      rw [mem]
      exact after_copy_writable entry done (resources.digestWrite p inside)
  · change (Crypto.Keccak256.ARM64.frameBase child &&& 15#64 == 0#64) = true
    rw [frame, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (s.sp - BitVec.ofNat 64 832).toNat &&& 15 = 0
    rw [show (15 : Nat) = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact stack_16 entry.stack 832 (by decide) (by decide)
  · rw [sp]
    change 400 ≤ (s.sp - BitVec.ofNat 64 432).toNat
    rw [stack_address entry.stack 432 (by decide)]
    have := entry.stack.reserve
    omega
  · rw [inputReg, mem]
    exact encoded_after_copy entry done
  · rw [pc, digestTarget, if_neg selected]
  · rw [status]
    exact done.2.2

end Discv5.Hash.ARM64
