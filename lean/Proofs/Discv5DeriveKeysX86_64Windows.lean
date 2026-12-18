import Proofs.Discv5DeriveKeysX86_64HMAC
import Proofs.Discv5DeriveKeysWindow

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.HMACSHA256.X86_64 (entryInputKey entryMessage entryScratch entryMac entryWorkspace entryReturn)
open Crypto.HKDFSHA256.X86_64 (extractFrame extractReturnSlot)

set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray}

theorem Layout.frameFacts (h : Layout s) :
    1272 ≤ (frameSP s).toNat ∧ (frameSP s).toNat % 16 = 0 ∧
    (Discv5.DeriveKeys.X86_64.stack s).base.toNat % 8 = 0 := by
  have room := h.room
  have aligned := h.aligned
  simp [Discv5.DeriveKeys.X86_64.stack, frameSP, BitVec.toNat_sub] at room aligned ⊢
  all_goals omega

theorem AtHMAC.available (e : AtHMAC base s v secret) (h : Layout s) :
    824 ≤ (v.regs.get .rsp).toNat ∧ (v.regs.get .rsp).toNat % 16 = 8 := by
  obtain ⟨room, aligned, _⟩ := h.frameFacts
  rw [e.stack]
  simp [BitVec.toNat_sub]
  omega

theorem AtHMAC.keyWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.X86_64.stack s) (entryInputKey v 88) 1336 88 := by
  refine ⟨?_, h.valid, by change 1336 + 88 ≤ 2088; decide⟩
  rw [entryInputKey, e.saltPtr]
  exact Layout.workSlice (s := s) 64 88

theorem AtHMAC.messageWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.X86_64.stack s) (entryMessage v 64) 1272 64 := by
  refine ⟨?_, h.valid, by change 1272 + 64 ≤ 2088; decide⟩
  rw [entryMessage, e.pointPtr]
  simpa only [BitVec.add_zero] using (Layout.workSlice (s := s) 0 64)

theorem AtHMAC.scratchWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.X86_64.stack s) (entryScratch v 136) 1424 136 := by
  refine ⟨?_, h.valid, by change 1424 + 136 ≤ 2088; decide⟩
  rw [entryScratch, e.scratchPtr]
  exact Layout.workSlice (s := s) 152 136

theorem AtHMAC.macWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.X86_64.stack s) (entryMac v) 1584 32 := by
  refine ⟨?_, h.valid, by change 1584 + 32 ≤ 2088; decide⟩
  rw [entryMac, e.prkPtr]
  exact Layout.workSlice (s := s) 312 32

theorem AtHMAC.stackWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.X86_64.stack s) (entryWorkspace v) 424 824 := by
  refine ⟨?_, h.valid, by change 424 + 824 ≤ 2088; decide⟩
  rw [entryWorkspace, e.stack]
  unfold regionSlice Discv5.DeriveKeys.X86_64.stack
  congr 1
  bv_omega

theorem AtHMAC.retWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.X86_64.stack s) (entryReturn v) 1248 8 := by
  refine ⟨?_, h.valid, by change 1248 + 8 ≤ 2088; decide⟩
  rw [entryReturn, e.stack]
  unfold regionSlice Discv5.DeriveKeys.X86_64.stack
  congr 1
  bv_omega

theorem ExtractSite.frameWindow (e : ExtractSite layout s u secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.X86_64.stack s) (extractFrame u) 1248 16 := by
  refine ⟨?_, h.valid, by change 1248 + 16 ≤ 2088; decide⟩
  rw [extractFrame, e.stack]
  unfold regionSlice Discv5.DeriveKeys.X86_64.stack
  congr 1
  bv_omega

theorem ExtractSite.linkWindow (e : ExtractSite layout s u secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.X86_64.stack s) (extractReturnSlot u) 1264 8 := by
  refine ⟨?_, h.valid, by change 1264 + 8 ≤ 2088; decide⟩
  rw [extractReturnSlot, e.stack]
  exact slot_eq s

end Discv5.DeriveKeys.X86_64
