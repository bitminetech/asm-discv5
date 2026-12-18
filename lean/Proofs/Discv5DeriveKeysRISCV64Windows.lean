import Proofs.Discv5DeriveKeysRISCV64HMAC
import Proofs.Discv5DeriveKeysWindow

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.HMACSHA256.RISCV64 (entryKeyInput entryMessageInput entryScratch entryMac entryWorkspace)
open Crypto.HKDFSHA256.RISCV64 (extractFrame extractStack)

set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

theorem Layout.frameFacts (h : Layout s) :
    1392 ≤ (frameSP s).toNat ∧ (frameSP s).toNat % 16 = 0 ∧
    (Discv5.DeriveKeys.RISCV64.stack s).base.toNat % 8 = 0 := by
  have room := h.room
  have aligned := h.aligned
  simp [Discv5.DeriveKeys.RISCV64.stack, frameSP, BitVec.toNat_sub] at room aligned ⊢
  all_goals omega

theorem AtHMAC.available (e : AtHMAC base s v secret) (h : Layout s) :
    896 ≤ (v.reg 2).toNat ∧ (v.reg 2).toNat % 16 = 0 := by
  obtain ⟨room, aligned, _⟩ := h.frameFacts
  rw [e.stack]
  simp [BitVec.toNat_sub]
  omega

theorem AtHMAC.keyWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.RISCV64.stack s) (entryKeyInput v 88) 1568 88 := by
  refine ⟨?_, h.valid, by change 1568 + 88 ≤ 2256; decide⟩
  rw [entryKeyInput, show v.reg 10#5 = workspace s + 64#64 from e.saltPtr]
  exact Layout.workSlice (s := s) 64 88

theorem AtHMAC.messageWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.RISCV64.stack s) (entryMessageInput v 64) 1504 64 := by
  refine ⟨?_, h.valid, by change 1504 + 64 ≤ 2256; decide⟩
  rw [entryMessageInput, show v.reg 11#5 = workspace s from e.pointPtr]
  simpa only [BitVec.add_zero] using (Layout.workSlice (s := s) 0 64)

theorem AtHMAC.scratchWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.RISCV64.stack s) (entryScratch v 136) 1656 136 := by
  refine ⟨?_, h.valid, by change 1656 + 136 ≤ 2256; decide⟩
  rw [entryScratch, show v.reg 12#5 = workspace s + 152#64 from e.scratchPtr]
  exact Layout.workSlice (s := s) 152 136

theorem AtHMAC.macWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.RISCV64.stack s) (entryMac v) 1816 32 := by
  refine ⟨?_, h.valid, by change 1816 + 32 ≤ 2256; decide⟩
  rw [entryMac, show v.reg 13#5 = workspace s + 312#64 from e.prkPtr]
  exact Layout.workSlice (s := s) 312 32

theorem AtHMAC.stackWindow (e : AtHMAC base s v secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.RISCV64.stack s) (entryWorkspace v) 480 896 := by
  refine ⟨?_, h.valid, by change 480 + 896 ≤ 2256; decide⟩
  rw [entryWorkspace, show v.reg 2#5 = frameSP s - 16#64 from e.stack]
  unfold stackRegion regionSlice Discv5.DeriveKeys.RISCV64.stack
  congr 1
  bv_omega

theorem ExtractSite.frameWindow (e : ExtractSite layout s u secret) (h : Layout s) :
    Window (Discv5.DeriveKeys.RISCV64.stack s) (extractFrame u) 1376 16 := by
  refine ⟨?_, h.valid, by change 1376 + 16 ≤ 2256; decide⟩
  rw [extractFrame, extractStack, show u.reg 2#5 = frameSP s from e.stack]
  unfold regionSlice Discv5.DeriveKeys.RISCV64.stack
  congr 1
  bv_omega

end Discv5.DeriveKeys.RISCV64
