import ImportedProofs.Secp256k1Sign.ReturnX86_64
import Proofs.Discv5IDVerifyX86SavedMemory

namespace Discv5.IDSign.X86_64
open Crypto.Secp256k1.Sign.X86_64
open Crypto.Baseline (BorrowScope)
set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

open X86
open Crypto.X86_64 (Environment byteView byteView_read savedReg)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.IDVerify.X86_64 (entered_saved_slots entered_return_slot)
open Discv5.Bucket.X86_64 (read_write_word)

variable {fast os base} {c : Nested fast os base} {initial out : Cpu}

theorem Scheduled.frame {scope : BorrowScope} {env : Environment scope} {tick events}
    (run : Scheduled c env tick events out)
    (live : initial.ms = none) (target : canonical (returnPC initial) = true)
    (stack : c.cpu.regs.get .rsp = initial.regs.get .rsp - 256#64)
    (resume : canonical (out.rip + 11#64) = true)
    (kept : ∀ i < 56, c.cpu.mem.read (savedBase initial + BitVec.ofNat 64 i) =
      (pushedMemory initial 6).read (savedBase initial + BitVec.ofNat 64 i))
    (visible : ∀ i < 56, let p := savedBase initial + BitVec.ofNat 64 i
                         scope.protected p ∧ ¬ (borrowScope fast os base c.cpu).exclusive p) :
    Frame initial (translate out) := by
  have post := run.2.1
  have word (offset : Nat) (within : offset + 8 ≤ 56) :
      out.mem.readSize .q (savedBase initial + BitVec.ofNat 64 offset) =
        (Crypto.ChaCha20.X86_64.execute IDVerify.X86_64.entry initial).mem.readSize .q
          (savedBase initial + BitVec.ofNat 64 offset) := by
    rw [(IDVerify.X86_64.entry_effect initial live).memory]
    apply Mem.readN_congr
    intro i hi
    change i < 8 at hi
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have h := visible (offset + i) (by omega)
    have read := Crypto.ARM64.Imported.read8_of_cell _ (run.2.2.1 _ h.1 h.2)
    simp only [byteView_read] at read
    exact read.trans (kept _ (by omega))
  have link := word 48 (by decide)
  have address : savedBase initial + BitVec.ofNat 64 48 = initial.regs.get .rsp := by
    unfold savedBase
    bv_omega
  rw [address] at link
  rw [status_effect out post.live resume]
  refine ⟨post.live,target,?_,link.trans (entered_return_slot initial live),?_⟩
  · change out.regs.get .rsp = _
    rw [post.stack,stack]
    bv_omega
  · intro i
    have within : ∀ j : Fin 6, savedOffset j + 8 ≤ 56 := by decide +kernel
    exact (word (savedOffset i) (within i)).trans (entered_saved_slots initial live i)

end Discv5.IDSign.X86_64
