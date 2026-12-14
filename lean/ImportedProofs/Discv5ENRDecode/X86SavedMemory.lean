import ImportedProofs.Discv5ENRDecode.X86Entry
import Proofs.HMACSHA256.X86FrameMemory

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256.X86_64 (enteredFrame savedBase savedOffset frame_saved_memory
  frame_saved_outside frame_saved_word)

theorem entered_saved_slots (s : Cpu) (live : s.ms = none) (slot : Fin 6) :
    (execute entry s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset slot)) =
      s.regs.get (savedReg slot) := by
  rw [(entry_effect s live).memory, ← frame_saved_memory .entry s]
  exact frame_saved_word .entry s slot

theorem entered_frame_keeps (s : Cpu) (live : s.ms = none) (p : Val)
    (outside : 48 ≤ (p - savedBase s).toNat) :
    (execute entry s).mem.read p = s.mem.read p := by
  rw [(entry_effect s live).memory, ← frame_saved_memory .entry s]
  exact frame_saved_outside .entry s p outside

theorem entered_return_slot (s : Cpu) (live : s.ms = none) :
    (execute entry s).mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
  apply Mem.readN_congr
  intro i within
  change i < 8 at within
  apply entered_frame_keeps s live
  simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg]
  have same : s.regs.get .rsp + BitVec.ofNat 64 i + (-(s.regs.get .rsp) + 48#64) = BitVec.ofNat 64 (48 + i) := by
    rw [BitVec.ofNat_add]
    bv_omega
  rw [same, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

end Discv5.ENRDecode.X86_64
