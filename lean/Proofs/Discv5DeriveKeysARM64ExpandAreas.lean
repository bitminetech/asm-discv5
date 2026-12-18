import Proofs.Discv5DeriveKeysAreas
import Proofs.Discv5DeriveKeysARM64HashRun

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Crypto.HKDFSHA256.ARM64 (expandBuffers expand ExpandCall ExpandInvocation expandProgram)
open Crypto.HKDFSHA256.ARM64 renaming expandCode → expandText
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Arm64 (State)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

def expansion (u : State) := expandBuffers u 56 120 224 56

theorem ExpandSite.placement (e : ExpandSite layout s u secret) :
    expansion u = expandRegions (workspace s) (expansion u).stack := by
  simp only [expansion, expandBuffers, expandRegions, e.prkPtr, e.infoPtr, e.lengthPtr,
    e.scratchPtr, e.outputPtr]

theorem ExpandSite.areas (e : ExpandSite layout s u secret) (h : Layout s) :
    Areas (Discv5.DeriveKeys.ARM64.stack s) (expansion u) 480 832 0 := by
  rw [e.placement]
  refine ⟨⟨Layout.workSlice (s := s) 288 56, h.valid,
      by change 1600 + 56 ≤ 2160; decide⟩,
    ⟨Layout.workSlice (s := s) 344 120, h.valid,
      by change 1656 + 120 ≤ 2160; decide⟩,
    ⟨Layout.workSlice (s := s) 464 8, h.valid,
      by change 1776 + 8 ≤ 2160; decide⟩,
    ⟨Layout.workSlice (s := s) 472 224, h.valid,
      by change 1784 + 224 ≤ 2160; decide⟩,
    ⟨Layout.workSlice (s := s) 696 56, h.valid,
      by change 2008 + 56 ≤ 2160; decide⟩,
    ⟨?_, h.valid, by change 480 + 832 ≤ 2160; decide⟩⟩
  simp only [expandRegions, expansion, expandBuffers, e.stack, stackRegion, regionSlice, Discv5.DeriveKeys.ARM64.stack]
  congr 1
  bv_omega

theorem ExpandSite.parameters (e : ExpandSite layout s u secret) :
    Crypto.HKDFSHA256.ExpandData (expansion u) u.mem
      (keyList (inputs s) secret) (context (inputs s)) 32 := by
  rw [e.placement]
  exact e.data _

theorem ExpandSite.available (e : ExpandSite layout s u secret) (h : Layout s) :
    832 ≤ (u.sp).toNat ∧ (u.sp).toNat % 16 = 0 := by
  obtain ⟨room, aligned, _⟩ := h.frameFacts
  rw [e.stack]
  omega

structure ExpandImage (base : Address) (s : State) : Prop extends HashImage base s where
  loaded : (expandProgram base).CodeLoaded s.mem
  separate : safeText s (expandProgram base)
  apart : ∀ p, expandText base p → ¬ (Discv5.DeriveKeys.ARM64.stack s).Contains p

end Discv5.DeriveKeys.ARM64
