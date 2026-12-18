import Proofs.Discv5DeriveKeysARM64HMAC
import Proofs.Discv5DeriveKeysWindow

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.HMACSHA256.ARM64 (entryKeyInput entryMessage entryScratch entryMac entryWorkspace)
open Crypto.HKDFSHA256.ARM64 (extractFrame extractStack)

set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

theorem Layout.frameFacts (h : Layout s) :
    1312 ≤ (frameSP s).toNat ∧ (frameSP s).toNat % 16 = 0 ∧
    (Discv5.DeriveKeys.ARM64.stack s).base.toNat % 8 = 0 := by
  have room := h.room
  have aligned := h.aligned
  simp [Discv5.DeriveKeys.ARM64.stack, frameSP, BitVec.toNat_sub] at room aligned ⊢
  all_goals omega

theorem AtHMAC.available (e : AtHMAC base s v secret) (h : Layout s) :
    800 ≤ (v.sp).toNat ∧ (v.sp).toNat % 16 = 0 := by
  obtain ⟨room, aligned, _⟩ := h.frameFacts
  rw [e.stack]
  simp [BitVec.toNat_sub]
  omega

theorem AtHMAC.keyWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.ARM64.stack s) (entryKeyInput v 88) 1376 88 := by
  refine ⟨?_, h.valid, by change 1376 + 88 ≤ 2160; decide⟩
  rw [entryKeyInput, e.saltPtr]
  exact Layout.workSlice (s := s) 64 88

theorem AtHMAC.messageWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.ARM64.stack s) (entryMessage v 64) 1312 64 := by
  refine ⟨?_, h.valid, by change 1312 + 64 ≤ 2160; decide⟩
  rw [entryMessage, e.pointPtr]
  simpa only [BitVec.add_zero] using (Layout.workSlice (s := s) 0 64)

theorem AtHMAC.scratchWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.ARM64.stack s) (entryScratch v 136) 1464 136 := by
  refine ⟨?_, h.valid, by change 1464 + 136 ≤ 2160; decide⟩
  rw [entryScratch, e.scratchPtr]
  exact Layout.workSlice (s := s) 152 136

theorem AtHMAC.macWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.ARM64.stack s) (entryMac v) 1624 32 := by
  refine ⟨?_, h.valid, by change 1624 + 32 ≤ 2160; decide⟩
  rw [entryMac, e.prkPtr]
  exact Layout.workSlice (s := s) 312 32

theorem AtHMAC.stackWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.ARM64.stack s) (entryWorkspace v) 496 800 := by
  refine ⟨?_, h.valid, by change 496 + 800 ≤ 2160; decide⟩
  rw [entryWorkspace, e.stack]
  unfold stackRegion regionSlice Discv5.DeriveKeys.ARM64.stack
  congr 1
  bv_omega

theorem ExtractSite.frameWindow (e : ExtractSite layout s u secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.ARM64.stack s) (extractFrame u) 1296 16 := by
  refine ⟨?_, h.valid, by change 1296 + 16 ≤ 2160; decide⟩
  rw [extractFrame, extractStack, e.stack]
  unfold regionSlice Discv5.DeriveKeys.ARM64.stack
  congr 1
  bv_omega

end Discv5.DeriveKeys.ARM64
