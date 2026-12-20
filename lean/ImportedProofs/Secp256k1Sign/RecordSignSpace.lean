import ImportedProofs.Secp256k1Sign.RecordOffset
import Proofs.Secp256k1Sign.OutputArea
import Proofs.HMACSHA256.RegionSlice

namespace Discv5.RecordBuild
open Crypto.Baseline (Region Address)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Secp256k1.Sign (Within)
open Crypto.ARM64.Imported (caller_region_contains_offset)
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

def keyRegion (state : Address) : Region := ⟨state,32⟩
def messageRegion (work : Address) : Region := ⟨work+1776,32⟩
def resultRegion (work : Address) : Region := ⟨work+1712,64⟩
def workspaceRegion (work : Address) : Region := ⟨work,2112⟩

/-- The lower reservation includes the call slot on x86 and the record
    builder's own save area on RISC-V. -/
structure SignSpace (state work : Address) (below : Nat) : Prop extends Space state work where
  available : below ≤ work.toNat
  aligned : work.toNat % 16 = 0
  key : state.toNat % 8 = 0
  distinct : (stackRegion work below).Disjoint ⟨state,2096⟩

namespace SignSpace
variable {state work : Address} {below : Nat} (h : SignSpace state work below)
include h

theorem valid : (stackRegion work below).Valid :=
  stackRegion_valid _ _ h.available

theorem workspace_valid : (workspaceRegion work).Valid := h.workValid

theorem key_valid : (keyRegion state).Valid := by
  have room := h.stateValid
  change state.toNat + 32 ≤ 2^64
  omega

theorem message_valid : (messageRegion work).Valid :=
  regionSlice_valid _ 1776 32 h.workspace_valid (by change 1776 + 32 ≤ 2112;decide)

theorem result_valid : (resultRegion work).Valid :=
  regionSlice_valid _ 1712 64 h.workspace_valid (by change 1712 + 64 ≤ 2112;decide)

theorem message_inside : Within (messageRegion work) (workspaceRegion work) :=
  regionSlice_inside _ 1776 32 h.workspace_valid (by change 1776 + 32 ≤ 2112;decide)

theorem result_inside : Within (resultRegion work) (workspaceRegion work) :=
  regionSlice_inside _ 1712 64 h.workspace_valid (by change 1712 + 64 ≤ 2112;decide)

theorem key_result : (keyRegion state).Disjoint (resultRegion work) := by
  rintro p ⟨inside,out⟩
  apply h.disjoint p _ (h.result_inside _ out)
  simp only [keyRegion,Region.Contains,Discv5.Baseline.Region.Contains] at inside ⊢
  omega

theorem message_result : (messageRegion work).Disjoint (resultRegion work) := by
  have off := regionSlices_disjoint _ 1712 64 1776 32 h.workspace_valid (by decide) (by change 1776 + 32 ≤ 2112;decide)
  exact fun p hit => off p ⟨hit.2,hit.1⟩

theorem lower_key : (stackRegion work below).Disjoint (keyRegion state) := by
  rintro p ⟨inside,key⟩
  apply h.distinct p
  refine ⟨inside,?_⟩
  simp only [keyRegion,Region.Contains] at key ⊢
  omega

theorem lower_workspace : (stackRegion work below).Disjoint (workspaceRegion work) := by
  have low := h.available
  rintro p ⟨inside,upper⟩
  simp only [Region.Contains,stackRegion,workspaceRegion] at inside upper
  bv_omega

theorem lower_message : (stackRegion work below).Disjoint (messageRegion work) :=
  fun p hit => h.lower_workspace p ⟨hit.1,h.message_inside p hit.2⟩

theorem lower_result : (stackRegion work below).Disjoint (resultRegion work) :=
  fun p hit => h.lower_workspace p ⟨hit.1,h.result_inside p hit.2⟩

theorem lower_byte (i : Nat) (hi : i < 64) :
    ¬(stackRegion work below).Contains (work + 1712 + BitVec.ofNat 64 i) :=
  fun hit => h.lower_result _ ⟨hit,caller_region_contains_offset _ h.result_valid i hi⟩

theorem aligned_buffers : (work + 1776).toNat % 8 = 0 ∧ (work + 1712).toNat % 8 = 0 := by
  have align := h.aligned
  have room := h.workValid
  constructor <;> bv_omega

end SignSpace
end Discv5.RecordBuild
