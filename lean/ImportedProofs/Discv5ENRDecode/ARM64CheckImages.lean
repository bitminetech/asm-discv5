import ImportedProofs.Discv5ENRDecode.ARM64CheckRun
import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationMapping

namespace Discv5.ENRDecode.ARM64.Check

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1 Crypto.Secp256k1.Verify.ARM64
open Discv5.IDVerify.Supplier.ARM64
open Curve (after take_span)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

variable {b : BitVec 64} {s t u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.ARM64.Imported (codeLoaded_iff caller_region_contains_offset)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)

structure Images (b ret : BitVec 64) (m : Memory) : Prop where
  aligned : b.toNat % 8 = 0
  reading : Readable m (region b)
  code : ∀ i, required i → (images b i).CodeLoaded m
  table : Table m b
  continuation : ∀ i, (images b i).fetch ret = none

variable {ret : BitVec 64} {m n : Memory}

theorem Images.loaded (c : Images b ret m) : Loaded b m := by
  refine ⟨c.code,?_⟩
  exact Readable.slice c.reading (off := 4688) (len := 464) (by change 4688 + 464 ≤ 0x1420;decide)

theorem Images.transfer (c : Images b ret m)
    (same : ∀ a, (region b).Contains a → n.cells a = m.cells a) : Images b ret n := by
  have v := c.reading.valid
  refine ⟨c.aligned, ⟨v, ?_⟩, ?_, c.table.transfer c.loaded.table.valid
    (fun a ha => same _ (table_inside v ha)), c.continuation⟩
  · intro a ha
    exact (Discv5.ENREndpoint.ARM64.canRead_same _ _ (fun j hj => by
      have : j = 0 := by omega
      subst j
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        same a ha)).trans (c.reading.bytes a ha)
  · intro i req
    obtain ⟨align, valid, checked⟩ := codeLoaded_iff.mp (c.code i req)
    refine codeLoaded_iff.mpr ⟨align, valid, fun j hj => ?_⟩
    have hit := text_inside v (image_held b i _ (caller_region_contains_offset (text b i) valid j hj))
    simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, same ((images b i).base + BitVec.ofNat 64 j) hit] using checked j hj

end Discv5.ENRDecode.ARM64.Check
