import ImportedProofs.Discv5ENRDecode.ARM64AuthenticationMemory

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.HMACSHA256 (regionSlice)
open Discv5.Imported.Secp256k1Decompress.ARM64 (SerialResult)
open Discv5.Copy.ARM64 (writeBytes_perm readBytes_length)
open Discv5.RLPHeader.ARM64 (length tag)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem AuthenticationRegisters.identity (s : State) : AuthenticationRegisters s s :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- At least the signature payload is excluded when reconstructing the signed list. -/
theorem contentWithinHashCapacity {base target wire rows s}
    (geometry : ContentGeometry base target wire rows s) (wireBound : wire.size ≤ 300) :
    (rebuiltContent (contentHeaderEntry base target s)).length ≤ 245 := by
  let e := contentHeaderEntry base target s
  have valid : Discv5.RLPHeader.ValidBase (tag e) := Or.inr geometry.listTag
  have bounded : Discv5.LogDistance.bitLength (length e) ≤ 64 :=
    Discv5.LogDistance.bitLength_bound _ _
  have prefixSize : (contentHeaderBytes e).length ≤ 9 := by
    unfold contentHeaderBytes
    rw [Discv5.RLPHeader.ethlibReference_eq _ _ valid]
    simp only [Discv5.RLPHeader.reference, Discv5.RLPHeader.payload, List.length_cons]
    split
    · decide
    · simp only [Discv5.StoreBE.encode_length, Discv5.RLPHeader.lengthBytes]
      omega
  change (rebuiltContent e).length ≤ 245
  simp only [rebuiltContent, List.length_append, readBytes_length]
  have content := geometry.width
  change contentCopyLength e = _ at content
  omega

theorem MutableMapping.readWritten {m : Memory} {r : Region} (mapped : MutableMapping m r)
    (off : Nat) (data : List (BitVec 8)) (fits : off + data.length ≤ r.bytes) :
    Readable (m.writeBytes (r.base + BitVec.ofNat 64 off) data) (regionSlice r off data.length) := by
  have window := mapped.slice fits
  refine ⟨window.valid, fun a h => ?_⟩
  have access := window.read a h
  obtain ⟨i, hi, rfl⟩ := regionWithin h
  exact writtenByte_readable hi access

namespace AuthenticationMemory

variable {base target copy sha keccak calls encoded scratch out stack s}
    (mem : AuthenticationMemory base target copy sha keccak calls encoded scratch out stack s)
include mem

theorem afterNode {point node : State}
    (serial : SerialResult (decompressEntry base target (requiredKeysGate base s)) point)
    (perm : ∀ a, point.mem.perm a = s.mem.perm a)
    (hash : PublishedHash (target .hash) calls
      (pointHashEntry base target (decompressReturnGate base point)) node) :
    AuthenticationMemory base target copy sha keccak calls encoded scratch out stack node :=
  mem.move (afterPointHashRegisters serial hash.serial)
    (fun a => (hash.permissions a).trans (perm a)) (fun _ => afterPointHashFrame serial hash.serial)

theorem afterSignature {signed} (copied : SignatureCopied s signed) :
    AuthenticationMemory base target copy sha keccak calls encoded scratch out stack signed := by
  apply mem.move (afterSignatureRegisters copied)
  · intro a
    rw [copied.memory, writeBytes_perm]
  · exact fun _ h => afterSignatureFrame (.identity s) copied (fun x => h x.subset)

theorem afterRebuild {rebuilt} (copied : ContentRebuilt base target s rebuilt)
    (width : (rebuiltContent (contentHeaderEntry base target s)).length ≤ 309) :
    AuthenticationMemory base target copy sha keccak calls encoded scratch out stack rebuilt := by
  apply mem.move (afterRebuildRegisters copied)
  · intro a
    rw [copied.memory, writeBytes_perm]
  · exact fun _ h => afterRebuildFrame (.identity s) copied width (fun x => h x.subset)

theorem afterDigest {ready} (hash : PublishedHash (target .hash) calls (contentHashEntry base target s) ready) :
    AuthenticationMemory base target copy sha keccak calls encoded scratch out stack ready :=
  mem.move (afterContentHashRegisters hash.serial) hash.permissions
    (fun _ h => afterContentHashFrame (.identity s) hash.serial (fun x => h x.subset))

end AuthenticationMemory
end Discv5.ENRDecode.ARM64
