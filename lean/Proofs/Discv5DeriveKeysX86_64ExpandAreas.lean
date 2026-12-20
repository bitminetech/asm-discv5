import Proofs.Discv5DeriveKeysAreas
import Proofs.Discv5DeriveKeysX86_64HashRun

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Crypto.HKDFSHA256.X86_64 (expandBuffers expand ExpandCall ExpandInvocation returnSlot expandImage)
open Crypto.HKDFSHA256.X86_64 renaming expandCode → expandText
open Crypto.HMACSHA256 (regionSlice stackRegion)
open X86
open Crypto.X86_64 (byteView imageRegion ImageLoaded byteView_read64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

def expansion (u : Cpu) := expandBuffers u 56 120 224 56

theorem ExpandSite.placement (e : ExpandSite layout s u secret) :
    expansion u = expandRegions (workspace s) (expansion u).stack := by
  simp only [expansion, expandBuffers, Crypto.HKDFSHA256.X86_64.expandBuffersWith, expandRegions, e.prkPtr, e.infoPtr, e.lengthPtr,
    e.scratchPtr, e.outputPtr]

theorem ExpandSite.areas (e : ExpandSite layout s u secret) (h : Layout s) :
    Areas (Discv5.DeriveKeys.X86_64.stack s) (expansion u) 408 864 0 := by
  rw [e.placement]
  refine ⟨⟨Layout.workSlice (s := s) 288 56, h.valid,
      by change 1560 + 56 ≤ 2088; decide⟩,
    ⟨Layout.workSlice (s := s) 344 120, h.valid,
      by change 1616 + 120 ≤ 2088; decide⟩,
    ⟨Layout.workSlice (s := s) 464 8, h.valid,
      by change 1736 + 8 ≤ 2088; decide⟩,
    ⟨Layout.workSlice (s := s) 472 224, h.valid,
      by change 1744 + 224 ≤ 2088; decide⟩,
    ⟨Layout.workSlice (s := s) 696 56, h.valid,
      by change 1968 + 56 ≤ 2088; decide⟩,
    ⟨?_, h.valid, by change 408 + 864 ≤ 2088; decide⟩⟩
  simp only [expandRegions, expansion, expandBuffers, Crypto.HKDFSHA256.X86_64.expandBuffersWith, e.stack, regionSlice, Discv5.DeriveKeys.X86_64.stack]
  congr 1
  bv_omega

theorem ExpandSite.parameters (e : ExpandSite layout s u secret) :
    Crypto.HKDFSHA256.ExpandData (expansion u) (byteView u.mem)
      (keyList (inputs s) secret) (context (inputs s)) 32 := by
  rw [e.placement]
  exact e.data _

theorem ExpandSite.available (e : ExpandSite layout s u secret) (h : Layout s) :
    856 ≤ (u.regs.get .rsp).toNat ∧ (u.regs.get .rsp).toNat % 16 = 8 := by
  obtain ⟨room, aligned, _⟩ := h.frameFacts
  rw [e.stack]
  simp [BitVec.toNat_sub]
  omega

structure ExpandImage (base : Address) (s : Cpu) (a : Authority) : Prop extends HashImage base s a where
  body : TextGrant base s a expand
  apart : ∀ p, expandText base p → ¬ (Discv5.DeriveKeys.X86_64.stack s).Contains p

end Discv5.DeriveKeys.X86_64
