import Proofs.Discv5DeriveKeysAreas
import Proofs.Discv5DeriveKeysRISCV64HashRun

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Crypto.HKDFSHA256.RISCV64 (expandBuffers expand ExpandCall ExpandInvocation)
open Crypto.HKDFSHA256.RISCV64 renaming expandCode → expandText
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.RISCV64 (CPU Memory callerImage)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

def expansion (u : CPU) := expandBuffers u 56 120 224 56

theorem ExpandSite.placement (e : ExpandSite layout s u secret) :
    expansion u = expandRegions (workspace s) (expansion u).stack := by
  simp only [expansion, expandBuffers, expandRegions, e.prkPtr, e.infoPtr, e.lengthPtr,
    e.scratchPtr, e.outputPtr]

theorem ExpandSite.areas (e : ExpandSite layout s u secret) (h : Layout s) :
    Areas (Discv5.DeriveKeys.RISCV64.stack s) (expansion u) 464 928 112 := by
  rw [e.placement]
  refine ⟨⟨Layout.workSlice (s := s) 288 56, h.valid,
      by change 1792 + 56 ≤ 2256; decide⟩,
    ⟨Layout.workSlice (s := s) 344 120, h.valid,
      by change 1848 + 120 ≤ 2256; decide⟩,
    ⟨Layout.workSlice (s := s) 464 8, h.valid,
      by change 1968 + 8 ≤ 2256; decide⟩,
    ⟨Layout.workSlice (s := s) 472 224, h.valid,
      by change 1976 + 224 ≤ 2256; decide⟩,
    ⟨Layout.workSlice (s := s) 696 56, h.valid,
      by change 2200 + 56 ≤ 2256; decide⟩,
    ⟨?_, h.valid, by change 464 + 928 ≤ 2256; decide⟩⟩
  simp only [expandRegions, expansion, expandBuffers, e.stack, stackRegion, regionSlice, Discv5.DeriveKeys.RISCV64.stack]
  congr 1
  bv_omega

theorem ExpandSite.parameters (e : ExpandSite layout s u secret) :
    Crypto.HKDFSHA256.ExpandData (expansion u) u.mem
      (keyList (inputs s) secret) (context (inputs s)) 32 := by
  rw [e.placement]
  exact e.data _

theorem ExpandSite.available (e : ExpandSite layout s u secret) (h : Layout s) :
    928 ≤ (u.reg 2).toNat ∧ (u.reg 2).toNat % 16 = 0 := by
  obtain ⟨room, aligned, _⟩ := h.frameFacts
  rw [e.stack]
  omega

structure ExpandImage (base : Address) (s : CPU) : Prop extends HashImage base s where
  body : TextGrant base s expand
  apart : ∀ p, expandText base p → ¬ (Discv5.DeriveKeys.RISCV64.stack s).Contains p

end Discv5.DeriveKeys.RISCV64
