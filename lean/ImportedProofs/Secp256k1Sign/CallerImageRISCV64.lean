import ImportedProofs.Secp256k1Sign.CopyLoaderRISCV64
import ImportedProofs.Secp256k1Sign.HashRunRISCV64

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission)
open Discv5.Hash.RISCV64 (wrapperStack wrapperFrame)
open Crypto.Baseline (Region)

theorem wrapper_bytes_after_hash {linked : LinkLayout}
    {initial before hashed : CPU}
    (previous : ∀ j < (image linked).length,
      before.mem.read8 (linkedAddress linked + BitVec.ofNat 64 j) =
        initial.mem.read8 (linkedAddress linked + BitVec.ofNat 64 j))
    (apart : ∀ j < (image linked).length,
      let a := linkedAddress linked + BitVec.ofNat 64 j
      let child := hashEntry linked (Edge.digest.prepare before)
      ¬(wrapperStack child).Contains a ∧ ¬(Region.mk (wrapperFrame child - 480) 480).Contains a ∧
        ¬(Region.mk (child.reg 12) 32).Contains a)
    (frame : ∀ a,
      let child := hashEntry linked (Edge.digest.prepare before)
      ¬(wrapperStack child).Contains a →
      ¬(Region.mk (wrapperFrame child - 480) 480).Contains a →
      ¬(Region.mk (child.reg 12) 32).Contains a →
        hashed.mem.read8 a = before.mem.read8 a) :
    ∀ j < (image linked).length,
      hashed.mem.read8 (linkedAddress linked + BitVec.ofNat 64 j) =
        initial.mem.read8 (linkedAddress linked + BitVec.ofNat 64 j) := by
  intro i within
  obtain ⟨offWrapper, offSHA, offDigest⟩ := apart i within
  exact (frame _ offWrapper offSHA offDigest).trans (previous i within)

end Discv5.IDSign.RISCV64
