import ImportedProofs.Discv5ENRDecode.ARM64PointHashMapping

namespace Discv5.ENRDecode.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.ARM64.Imported (caller_region_contains_offset callerImage program_code_length codeLoaded_iff)
open Discv5.Hash.ARM64
open EthLib.Cryptography.Hash.Keccak (ROUNDS)
open Crypto.Keccak256 (wordAddress)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem codeLoaded_sameCells {p : Program} {m n : Memory}
    (loaded : p.CodeLoaded m)
    (same : ∀ i < p.code.length, n.cells (p.base + BitVec.ofNat 64 i) =
      m.cells (p.base + BitVec.ofNat 64 i)) : p.CodeLoaded n := by
  obtain ⟨aligned, valid, checked⟩ := codeLoaded_iff.mp loaded
  refine codeLoaded_iff.mpr ⟨aligned, valid, fun i hi => ?_⟩
  simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, same i hi] using checked i hi

theorem Readable.sameCells {r : Region} {m n : Memory} (read : Readable m r)
    (same : ∀ a, r.Contains a → n.cells a = m.cells a) : Readable n r := by
  refine ⟨read.valid, fun a h => ?_⟩
  simpa only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree,
    same a h] using read.bytes a h

/-- None of the caller's writes may overlap the hash code or the Keccak round table. -/
theorem HashImageMap.transport {base copy sha keccak : BitVec 64} {calls : CallWords} {m n : Memory}
    {scratch out stack : Region}
    (images : HashImageMap base copy sha keccak calls m)
    (stackApart : HashImagesApart base copy sha keccak stack)
    (scratchApart : HashImagesApart base copy sha keccak scratch)
    (outApart : HashImagesApart base copy sha keccak out)
    (frame : ∀ a, ¬ stack.Contains a → ¬ scratch.Contains a → ¬ out.Contains a →
      n.cells a = m.cells a) :
    HashImageMap base copy sha keccak calls n := by
  have keep {r : Region} (st : r.Disjoint stack) (sc : r.Disjoint scratch) (o : r.Disjoint out)
      (a : BitVec 64) (inside : r.Contains a) : n.cells a = m.cells a :=
    frame a (fun h => st a ⟨inside, h⟩) (fun h => sc a ⟨inside, h⟩) (fun h => o a ⟨inside, h⟩)
  have k := keep stackApart.keccakCode scratchApart.keccakCode outApart.keccakCode
  refine ⟨images.copyValid, copyImage_ofSameCells images.copyLoaded ?_, images.wrapperValid,
    codeLoaded_sameCells images.wrapperLoaded ?_, images.copyReloc, images.resumeAligned,
    images.resumeSeparate, images.shaValid, ?_,
    Readable.sameCells images.keccakRead k, codeLoaded_sameCells images.keccakLoaded ?_, ?_,
    images.relocations, images.wrapperKeccak⟩
  · exact fun i hi => keep stackApart.copying scratchApart.copying outApart.copying _
      (caller_region_contains_offset _ images.copyValid i hi)
  · exact fun i hi => keep stackApart.wrapper scratchApart.wrapper outApart.wrapper _
      (caller_region_contains_offset _ images.wrapperValid i (by rwa [wrapper_bytes] at hi))
  · intro i hi
    have same := keep stackApart.shaCode scratchApart.shaCode outApart.shaCode _
      (caller_region_contains_offset _ images.shaValid i (by rwa [program_code_length] at hi))
    change n.cells (sha + BitVec.ofNat 64 i) = m.cells (sha + BitVec.ofNat 64 i) at same
    simpa only [Memory.read8, same] using images.shaBytes i hi
  · intro i hi
    have size : (Crypto.Keccak256.ARM64.program keccak).code.length ≤ (keccakImage keccak).bytes := by
      change (Crypto.Keccak256.ARM64.program 0#64).code.length ≤ 0x5c0 + 8 * ROUNDS
      decide +kernel
    exact k _ (caller_region_contains_offset _ images.keccakRead.valid i (Nat.lt_of_lt_of_le hi size))
  · intro i
    refine Eq.trans ?_ (images.keccakConstants i)
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro j hj
    apply k
    have addr : wordAddress (keccak + 0x5c0#64) i.val + BitVec.ofNat 64 j =
        keccak + BitVec.ofNat 64 (0x5c0 + 8 * i.val + j) := by
      rw [wordAddress, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        Nat.add_assoc]
    rw [addr]
    exact caller_region_contains_offset _ images.keccakRead.valid _ (by
      change 0x5c0 + 8 * i.val + j < 0x5c0 + 8 * ROUNDS
      omega)

end Discv5.ENRDecode.ARM64
