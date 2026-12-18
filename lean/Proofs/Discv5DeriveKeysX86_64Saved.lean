import Proofs.Discv5DeriveKeysX86_64Tail
import Proofs.Discv5DeriveKeysPreserve
import Proofs.HMACSHA256.X86FrameMemory

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase savedOffset frame_saved_memory
  frame_saved_outside frame_saved_word)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

structure Saved (s : Cpu) (m : Mem) : Prop where
  slots : ∀ i : Fin 6, m.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
    s.regs.get (savedReg i)
  link : m.readSize .q (s.regs.get .rsp) = returnPC s

theorem Saved.keep {s : Cpu} {m n : Mem} (saved : Saved s m)
    (same : Retains (byteView m) (byteView n) (frameSP s) 760 816) : Saved s n := by
  constructor
  · intro i
    have small : savedOffset i ≤ 40 := by unfold savedOffset; omega
    have kept := same.word (760 + savedOffset i) (by omega) (by omega)
    have top : frameSP s + BitVec.ofNat 64 760 = savedBase s := by
      unfold frameSP savedBase
      bv_omega
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, top, ← byteView_read64, ← byteView_read64] at kept
    exact kept.trans (saved.slots i)
  · have kept := same.word 808 (by decide) (by decide)
    have top : frameSP s + BitVec.ofNat 64 808 = s.regs.get .rsp := by unfold frameSP; bv_omega
    rw [top, ← byteView_read64, ← byteView_read64] at kept
    exact kept.trans saved.link

theorem entered_saved (s : Cpu) : Saved s (preparedMemory s) := by
  have pushed : Saved s (pushedMemory s 6) := by
    rw [← frame_saved_memory .entry s]
    refine ⟨frame_saved_word .entry s, ?_⟩
    apply Mem.readN_congr
    intro i fit
    change i < 8 at fit
    apply frame_saved_outside
    have small : (BitVec.ofNat 64 i).toNat < 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact fit
    unfold savedBase
    bv_omega
  apply pushed.keep
  simp only [preparedMemory, byteView_write64]
  exact header_preserves _ _ (by decide) (by decide)

theorem entered_unchanged (s : Cpu) (a : Val) (away : 808 ≤ (a - frameSP s).toNat) :
    (byteView (preparedMemory s)).cells a = (byteView s.mem).cells a := by
  simp only [preparedMemory, byteView_write64]
  change (putHeader (byteView (pushedMemory s 6)) (frameSP s) 64 33).cells a = _
  rw [putHeader_outside _ _ _ _ _ (by omega), ← frame_saved_memory .entry s]
  unfold frameSP at away
  have eq := frame_saved_outside .entry s a (by unfold savedBase; bv_omega)
  simp [byteView, Arm64.Memory.ofFn, eq]

theorem restore_abi {s body : Cpu} (live : body.ms = none)
    (target : canonical (returnPC s) = true)
    (frame : body.regs.get .rsp = frameSP s) (saved : Saved s body.mem) :
    Returned s body (execute leave body) :=
  leave_effect s body live target frame saved.link saved.slots

end Discv5.DeriveKeys.X86_64
