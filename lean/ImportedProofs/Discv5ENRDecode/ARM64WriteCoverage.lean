import Proofs.Discv5CopyARM64Memory
import Proofs.Discv5BucketARM64Memory

namespace Discv5.ENRDecode.ARM64

open Arm64
open Discv5.Copy.ARM64 (writeBytes_allPerm)

private theorem writeBytes_notLazy {m : Memory} {base : BitVec 64} {data : List (BitVec 8)}
    {a : BitVec 64} (hit : ∃ i < data.length, a = base + BitVec.ofNat 64 i) :
    (m.writeBytes base data).isLazyFree a = false := by
  induction data generalizing m base a with
  | nil => simp at hit
  | cons value rest ih =>
    rcases hit with ⟨i, hi, rfl⟩
    cases i with
    | zero =>
      change ((m.write8 base value).writeBytes (base + 1#64) rest).isLazyFree (base + 0#64) = false
      rw [BitVec.add_zero]
      by_cases hitRest : ∃ j < rest.length, base = base + 1#64 + BitVec.ofNat 64 j
      · exact ih hitRest
      · have outside : ¬ Discv5.Zero.ARM64.Within (base + 1#64) rest.length base := by
          simpa only [Discv5.Zero.ARM64.Within, eq_comm] using hitRest
        have same := Discv5.Copy.ARM64.writeBytes_outside (m.write8 base value) (base + 1#64) base rest outside
        simp only [Memory.isLazyFree, same]
        change (m.write8 base value).isLazyFree base = false
        simp only [Memory.isLazyFree, Memory.write8]
        cases m.rawPerm base <;> rfl
    | succ i =>
      change ((m.write8 base value).writeBytes (base + 1#64) rest).isLazyFree
        (base + BitVec.ofNat 64 (i + 1)) = false
      apply ih
      refine ⟨i, by simp only [List.length_cons] at hi; omega, ?_⟩
      rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)]

theorem writtenByte_readable {m : Memory} {base : BitVec 64} {data : List (BitVec 8)}
    {i : Nat} (hi : i < data.length) (perm : (m.perm (base + BitVec.ofNat 64 i)).r = true) :
    (m.writeBytes base data).canRead (base + BitVec.ofNat 64 i) 1 = true := by
  rw [Memory.canRead, writeBytes_allPerm]
  simp [Memory.allPerm, Memory.allNoLazyFree, perm, writeBytes_notLazy ⟨i, hi, rfl⟩]

theorem writtenWord_readable {m : Memory} {base value : BitVec 64}
    (permit : ∀ i < 8, (m.perm (base + BitVec.ofNat 64 i)).r = true) :
    (m.write64 base value).canRead base 8 = true := by
  rw [Discv5.Bucket.ARM64.write64_bytes]
  apply Discv5.Bucket.ARM64.read_from_byte_grants
  intro i hi
  exact writtenByte_readable (by simpa only [Discv5.Bucket.ARM64.wordBytes, List.length_cons, List.length_nil]
    using hi) (permit i hi)

end Discv5.ENRDecode.ARM64
