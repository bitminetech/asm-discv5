import Proofs.Discv5IDVerifyARM64SupplierSite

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

open Crypto.Secp256k1.Verify.ARM64 (framed framed_effect frame_can_read framed_outside
  primePool CodeClear liftBase liftStart pointed_effect)
open Crypto.ARM64.Imported (codeLoaded_iff)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canWrite)
open Discv5.Hash.ARM64 (native_image_preserved)

def text (base : Addr) (i : Image) : Region :=
  ⟨(images base i).base,(images base i).code.length⟩

def pool (base : Addr) : Region := ⟨primePool base,464⟩

theorem Site.text_valid (z : Site base t) (i : Image) (req : required i) : (text base i).Valid :=
  (codeLoaded_iff.mp (z.loaded.code i req)).2.1

theorem Site.text_apart (z : Site base t) (i : Image) :
    (privateStack t).Disjoint (text base i) :=
  fun p h => z.apart p ⟨h.1,text_inside z.valid (image_held base i p h.2)⟩

theorem Site.code_clear (z : Site base t) (i : Image) (req : required i) :
    CodeClear (localSP t) 928 (images base i) :=
  z.access.clear (z.text_valid i req) (z.text_apart i)

theorem Site.framed_code (z : Site base t) (i : Image) (req : required i) :
    (images base i).CodeLoaded (framed t).mem := by
  apply native_image_preserved (z.loaded.code i req)
  intro j hj
  have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ (z.text_valid i req) j hj
  exact framed_outside z.launch.initial _ (fun f => z.text_apart i _ ⟨z.access.frame_in _ f,hit⟩)

theorem Site.pool_apart (z : Site base t) :
    (privateStack t).Disjoint (pool base) :=
  fun p h => z.apart p ⟨h.1,table_inside z.valid h.2⟩

theorem Site.pool_kept (z : Site base t) (p : Addr) (hit : (pool base).Contains p) :
    (framed t).mem.cells p = t.mem.cells p :=
  framed_outside z.launch.initial _ (fun f => z.pool_apart p ⟨z.access.frame_in _ f,hit⟩)

theorem Site.pool_read (z : Site base t) (off size : Nat) (fit : off + size ≤ 464) :
    Crypto.P256.PointLoad.ARM64.Readable (framed t).mem (regionSlice (pool base) off size) := by
  have read := z.loaded.table
  exact ⟨regionSlice_valid _ _ _ read.valid fit,fun p hp =>
    frame_can_read z.launch.initial p 1 (read.bytes p (regionSlice_inside _ _ _ read.valid fit p hp))⟩

theorem Site.pool_clear (z : Site base t) (off size : Nat) (fit : off + size ≤ 464) :
    (privateStack t).Disjoint (regionSlice (pool base) off size) :=
  fun p h => z.pool_apart p ⟨h.1,regionSlice_inside _ _ _ z.loaded.table.valid fit p h.2⟩

theorem Site.stack_access (z : Site base t) (off size : Nat) (fit : off + size ≤ 1856) :
    let r := regionSlice (privateStack t) off size
    Crypto.P256.PointLoad.ARM64.Readable (framed t).mem r ∧
      Crypto.P256.PointLoad.ARM64.Writable (framed t).mem r := by
  have grant := z.access.workspace
  have valid := grant.toReadable.valid
  have v := regionSlice_valid _ off size valid fit
  have inside := regionSlice_inside _ off size valid fit
  refine ⟨⟨v,fun p h => frame_can_read z.launch.initial _ _ (grant.bytes p (inside p h))⟩,
    ⟨v,?_⟩⟩
  intro p hp
  rw [(framed_effect z.launch.initial).memory,frameMem,writeWords_canWrite]
  exact grant.writes p (inside p hp)

theorem Site.lift_memory (z : Site base t) : (liftStart t).mem = (framed t).mem :=
  z.launch.called.memory.trans (pointed_effect z.launch.initial).memory

end Discv5.IDVerify.Supplier.ARM64
