import Proofs.Discv5IDVerifyARM64SupplierLoaded

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice regionSlice_valid regionSlice_inside
  regionSlices_disjoint)
open Crypto.Secp256k1.Verify.ARM64 (privateStack borrowScope frame keyBuffer messageBuffer
  signatureBuffer resultBuffer localSP)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Discv5.IDVerify.ARM64
open Discv5.MessageDecrypt.ARM64 (viewMemory viewMemory_readable viewMemory_writable)
open Discv5.Imported

set_option maxRecDepth 32000
set_option maxHeartbeats 3600000

variable {layout : LinkLayout} {s t u : State} {base : Addr}

open Crypto.Secp256k1.Verify (ClearRange)
open Crypto.Secp256k1.Verify.ARM64 (Initial framed framed_outside frame_can_read primePool
  request Grants)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)
open Crypto.Secp256k1.Sign (digest_kept SourceTable order)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)

structure Literals (m : Memory) (base : Addr) : Prop where
  values : SourceTable m (primePool base)
  half : (readLimbs m (primePool base + 432#64)).value = order / 2

variable {m n : Memory}

theorem Literals.transfer (h : Literals m base)
    (v : (⟨primePool base,464⟩ : Region).Valid)
    (cells : ∀ p, (⟨primePool base,464⟩ : Region).Contains p → n.cells p = m.cells p) :
    Literals n base := by
  have kept (off : Nat) (fits : off + 32 ≤ 464) :
      readLimbs n (primePool base + BitVec.ofNat 64 off) =
      readLimbs m (primePool base + BitVec.ofNat 64 off) :=
    read_limbs_on v cells off fits
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rw [kept 176 (by decide)]; exact h.values.square
  · rw [kept 208 (by decide)]; exact h.values.x
  · rw [kept 240 (by decide)]; exact h.values.y
  · rw [kept 40 (by decide)]; exact h.values.z
  · rw [kept 432 (by decide)]; exact h.half

theorem Access.clear (a : Access t) {r : Region} (v : r.Valid)
    (apart : (privateStack t).Disjoint r) :
    ClearRange (localSP t) 928 r.base r.bytes :=
  fun i hi hit => apart _ ⟨a.work_in _ hit,caller_region_contains_offset _ v i hi⟩

theorem Access.digest (a : Access t) (c : Initial base t) {p : Addr}
    (v : (⟨p,32⟩ : Region).Valid) (apart : (privateStack t).Disjoint ⟨p,32⟩) :
    digestAt (framed t).mem p = digestAt t.mem p :=
  digest_kept fun i => framed_outside c _ (fun hit => apart _
    ⟨a.frame_in _ hit,caller_region_contains_offset _ v _ i.isLt⟩)

theorem framed_reads (c : Initial base t) {r : Region} (data : Readable t.mem r)
    (off : Nat) (fits : off + 32 ≤ r.bytes) :
    Crypto.Secp256k1.ECDH.ARM64.Reads (framed t).mem (r.base + BitVec.ofNat 64 off) := by
  intro i
  apply frame_can_read c
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_read _ _ data.valid data.bytes _ _ (by have := i.isLt; omega)

theorem Access.grants (a : Access t) (g : Geometry t) (c : Initial base t)
    (loaded : Loaded base t.mem) (table : Literals t.mem base)
    (away : (privateStack t).Disjoint ⟨primePool base,464⟩) :
    Grants base (localSP t) (request t) (framed t).mem := by
  have split (off : Nat) (fit : off + 32 ≤ 64) :
      (regionSlice (signatureBuffer t) off 32).Valid ∧
      (privateStack t).Disjoint (regionSlice (signatureBuffer t) off 32) :=
    ⟨regionSlice_valid _ _ _ a.sig.valid fit,fun p hit => g.sig p
      ⟨hit.1,regionSlice_inside _ _ _ a.sig.valid fit p hit.2⟩⟩
  have first := split 0 (by decide)
  have second := split 32 (by decide)
  have h : regionSlice (signatureBuffer t) 0 32 = ⟨t.readReg64 .x2,32⟩ := by
    unfold signatureBuffer regionSlice
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  rw [h] at first
  have data := table.transfer (n := (framed t).mem) loaded.table.valid
    (fun p hp => framed_outside c p (fun hit => away p ⟨a.frame_in p hit,hp⟩))
  refine ⟨⟨a.clear a.hash.valid g.hash,a.clear first.1 first.2,a.clear second.1 second.2,
    a.clear loaded.table.valid away,?_,?_,?_,data.values,data.half⟩,?_,?_,?_,?_⟩
  · exact congrArg Crypto.Kzg.FrFromDigest.digestValue (a.digest c a.hash.valid g.hash)
  · exact congrArg Crypto.Kzg.FrFromDigest.digestValue (a.digest c first.1 first.2)
  · exact congrArg Crypto.Kzg.FrFromDigest.digestValue (a.digest c second.1 second.2)
  · have r := framed_reads c a.hash 0 (by change 0 + 32 ≤ 32; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at r
    exact r
  · have r := framed_reads c a.sig 0 (by change 0 + 32 ≤ 64; decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at r
    exact r
  · exact framed_reads c a.sig 32 (by change 32 + 32 ≤ 64; decide)
  · exact fun i _ fit => framed_reads c loaded.table i fit

end Discv5.IDVerify.Supplier.ARM64
