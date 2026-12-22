import Proofs.Discv5IDVerifyARM64SupplierSpills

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

open Crypto.ARM64.Imported (caller_region_contains_offset codeLoaded_iff)
open Crypto.Secp256k1.Verify.ARM64 (linkedText primePool)
open Discv5.MessageDecrypt.ARM64 (viewMemory_code)
open Discv5.Hash.ARM64 (native_image_preserved)

theorem image_held (base : Addr) (i : Image) (p : Addr)
    (hit : (⟨(images base i).base,(images base i).code.length⟩ : Region).Contains p) :
    linkedText base p := by
  cases i with
  | wrapper => exact .inr (.inl ⟨(),hit⟩)
  | lift r => exact .inl ⟨r,hit⟩
  | product r => exact .inr (.inr (.inl ⟨r,hit⟩))
  | inverse r => exact .inr (.inr (.inr (.inl ⟨r,hit⟩)))
  | scalar r => exact .inr (.inr (.inr (.inr ⟨r,hit⟩)))

/-- A unary scalar site uses the exponentiation image. Only the binary sites
    enter the field routine represented by the supplier's leaf image. -/
def required : Image → Prop
  | .scalar j => (Crypto.Secp256k1.Verify.scalarAt j).right ≠ none
  | _ => True

structure Loaded (base : Addr) (m : Memory) : Prop where
  code : ∀ i, required i → (images base i).CodeLoaded m
  table : Readable m ⟨primePool base,464⟩

theorem Loaded.projected (a : Loaded base t.mem) : Loaded base (project base t).mem := by
  refine ⟨fun i req => viewMemory_code (scope := borrowScope base t) (a.code i req)
    (fun p hit => .inl (.inl (image_held base i p hit))),?_⟩
  exact viewMemory_readable (scope := borrowScope base t) a.table
    (fun _ hit => .inl (.inr (.inl hit)))

theorem prepared_loaded (entry : CallerEntry layout s) (h : Hashed s u)
    (code : ∀ i, required i → (images base i).CodeLoaded s.mem)
    (readable : Readable s.mem (region base))
    (separate : (stack s).Disjoint (region base)) :
    Loaded base (project base (verifyChild layout s u)).mem := by
  apply Loaded.projected
  rw [(prepareVerify entry h).2.2.1]
  constructor
  · intro i req
    apply native_image_preserved (code i req)
    intro j hj
    have valid := (codeLoaded_iff.mp (code i req)).2.1
    have hit := caller_region_contains_offset
      ⟨(images base i).base,(images base i).code.length⟩ valid j hj
    have inside := text_inside readable.valid (image_held base i _ hit)
    exact h.outside _ (fun slot => separate _ ⟨slot,inside⟩)
  · have v := readable.valid
    have valid : (⟨primePool base,464⟩ : Region).Valid :=
      regionSlice_valid _ 4688 464 v (by change 4688 + 464 ≤ 0x1420; decide)
    exact ⟨valid,fun p hit => h.readable p 1 (readable.bytes p (table_inside v hit))⟩

end Discv5.IDVerify.Supplier.ARM64
