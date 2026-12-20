import ImportedProofs.Secp256k1Sign.RecordDigest
import ImportedProofs.Secp256k1Sign.RecordStable
import ImportedProofs.Secp256k1Sign.RecordHashed

namespace Discv5.RecordBuild
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxHeartbeats 2200000

variable {state work : Address} {below : Nat} (room : SignSpace state work below)
include room

theorem SignSpace.hash_space {stack : Address → Prop}
    (sub : ∀ q, stack q → (stackRegion work below).Contains q) : HashSpace state work stack := by
  refine ⟨room.toSpace,?_⟩
  rintro q (key | bytes) hit
  · exact room.distinct _ ⟨sub q hit,key⟩
  · apply room.lower_workspace q ⟨sub q hit,?_⟩
    simp only [workspaceRegion,Region.Contains,Baseline.Region.Contains] at bytes ⊢
    omega

theorem SignSpace.slice_below {offset len : Nat} (fit : offset + len ≤ below) (q : Address)
    (hit : (⟨work - BitVec.ofNat 64 (offset + len),len⟩ : Region).Contains q) :
    (stackRegion work below).Contains q := by
  apply regionSlice_inside _ (below - (offset + len)) len room.valid
    (by change below - (offset + len) + len ≤ below;omega)
  have address : regionSlice (stackRegion work below) (below - (offset + len)) len =
      (⟨work - BitVec.ofNat 64 (offset + len),len⟩ : Region) := by
    unfold regionSlice stackRegion
    congr 1
    have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel fit)
    rw [BitVec.ofNat_add] at eq
    bv_omega
  rw [address]
  exact hit

omit room in
theorem content_length {x : Input} (fit : (payload x).length ≤ 233) :
    (content x).length ≤ 304 := by
  have limit := (hash_ready x fit).1
  rw [pack_size,Hash.capacity] at limit
  exact limit

theorem SignSpace.content_slice {n : Nat} (bound : n ≤ 304) :
    (⟨work+1408,n⟩ : Region).Valid ∧
    ∀ q, (⟨work+1408,n⟩ : Region).Contains q → (workspaceRegion work).Contains q := by
  have fit : 1408 + n ≤ (workspaceRegion work).bytes := by change 1408 + n ≤ 2112;omega
  have eq : (⟨work+1408,n⟩ : Region) = regionSlice (workspaceRegion work) 1408 n := rfl
  rw [eq]
  exact ⟨Crypto.HMACSHA256.regionSlice_valid _ 1408 n room.workspace_valid fit,
    regionSlice_inside _ 1408 n room.workspace_valid fit⟩

end Discv5.RecordBuild
