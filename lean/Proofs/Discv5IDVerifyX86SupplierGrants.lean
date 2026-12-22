import Proofs.Discv5IDVerifyX86SupplierGeometry

namespace Discv5.IDVerify.Supplier.X86_64
open Crypto.Secp256k1.Verify.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open X86 Crypto.X86_64
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000
attribute [local irreducible] expected Crypto.Secp256k1.Verify.reference

open Crypto.Secp256k1.Verify (ClearRange Space Within work)
open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)

open Crypto.Secp256k1.Sign.X86_64 (Allowed)
open Crypto.Secp256k1.Sign (SourceTable order digest_kept)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrFromDigest (digestAt)
attribute [local irreducible] liftStart framed

private theorem allowed {a : Authority} {p : Val} (r : Readable a ⟨p,32⟩) :
    Allowed a false p := by
  rintro i q ⟨j,hj,rfl⟩
  change j < 8 at hj
  apply r.grant
  change (Region.mk p 32).Contains (p + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ r.valid _ (by change 8 * i.val + j < 32; omega)

private theorem read_part {a : Authority} {r : Region} (h : Readable a r)
    (i : Nat) (fit : i + 32 ≤ r.bytes) :
    Readable a ⟨r.base + BitVec.ofNat 64 i,32⟩ :=
  ⟨regionSlice_valid _ _ _ h.valid fit,
    fun p hit => h.grant _ (regionSlice_inside _ _ _ h.valid fit p hit)⟩

structure Constants (base : Val) (m : Mem) : Prop where
  table : SourceTable (byteView m) (primePool base)
  half : (readLimbs (byteView m) (primePool base + 432#64)).value = order / 2

namespace Access
variable {s : Cpu} {a : Authority} (h : Access s a)
include h

theorem read_digest {p : Val} (valid : (Region.mk p 32).Valid)
    (apart : (stack s).Disjoint ⟨p,32⟩) :
    digestAt (byteView (framed s).mem) p = digestAt (byteView s.mem) p := by
  apply digest_kept
  intro i
  have same := h.framed_memory (p + BitVec.ofNat 64 i.val)
    (fun hit => apart _ ⟨hit,caller_region_contains_offset _ valid i.val i.isLt⟩)
  simp only [byteView,Arm64.Memory.ofFn,same]

theorem grants (constants : Constants s.rip (framed s).mem) :
    Grants s.rip a (localSP s) (request s) (byteView (framed s).mem) := by
  let r := s.regs.get .rdx
  have first : Readable a ⟨r,32⟩ := by
    have part := read_part h.sig 0 (by change 0 + 32 ≤ 64; decide)
    simpa only [signature,signatureBuffer,BitVec.add_zero] using part
  have second : Readable a ⟨r + 32#64,32⟩ := read_part h.sig 32 (by change 32 + 32 ≤ 64; decide)
  have clear (i : Nat) (fit : i + 32 ≤ 64) :
      (stack s).Disjoint ⟨r + BitVec.ofNat 64 i,32⟩ := fun p hit =>
    h.stackSignature p ⟨hit.1,regionSlice_inside _ i 32 h.sig.valid fit p hit.2⟩
  have c : (stack s).Disjoint ⟨r,32⟩ := by simpa only [BitVec.add_zero] using clear 0 (by decide)
  have d := clear 32 (by decide)
  have pool := h.image_slice 6088 464 (by decide)
  have table : Readable a ⟨primePool s.rip,464⟩ := ⟨pool.1.extent,pool.1.read⟩
  have off : (stack s).Disjoint ⟨primePool s.rip,464⟩ :=
    fun p hit => h.stackCode p ⟨hit.1,pool.2 p hit.2⟩
  refine ⟨⟨h.clear h.digest.valid h.stackHash,h.clear first.valid c,h.clear second.valid d,
    h.clear table.valid off,?_,?_,?_,constants.table,constants.half⟩,
    allowed h.digest,allowed first,allowed second,fun i _ fit => allowed (read_part table i fit),
    h.target 1107 (by decide)⟩
  · exact congrArg _ (h.read_digest h.digest.valid h.stackHash)
  · exact congrArg _ (h.read_digest first.valid c)
  · exact congrArg _ (h.read_digest second.valid d)

end Access
end Discv5.IDVerify.Supplier.X86_64
