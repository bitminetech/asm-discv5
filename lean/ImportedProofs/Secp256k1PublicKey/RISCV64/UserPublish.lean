import ImportedProofs.Secp256k1PublicKey.RISCV64.Publish
import ImportedProofs.Secp256k1PublicKey.RISCV64.UserRejection

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.RISCV64.SailPort
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Discv5.Reseed.RISCV64
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Secp256k1PointDouble.RISCV64 (restore_memory restores)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)

def successExitOps : List Op := publish ++ closeFrame.map Op.core

private theorem execute_exit (s : CPU) :
    executeWrapper successExitOps s = execute closeFrame (published s) := by
  simp only [successExitOps, published, executeWrapper, List.foldl_append, List.foldl_map]
  rfl

set_option maxRecDepth 20000 in
theorem exit_count : successExitOps.length = 88 := by decide +kernel

structure ReturnedSuccess (entry out : CPU) (d : Nat) : Prop where
  pc : out.pc = entry.reg 1
  stack : out.reg 2 = entry.reg 2
  status : out.reg 10 = 0#64
  preserved : ∀ slot ∈ frameSlots, out.reg slot.register = entry.reg slot.register
  output : Matches d (.valid (compressedAt out.mem (entry.reg 11)))

set_option maxRecDepth 26000 in
set_option maxHeartbeats 6000000 in
theorem successful_exit_effect {entry s : CPU} {d : Nat}
    (stack : s.reg 2 = entry.reg 2 - 400#64) (output : s.reg 18 = entry.reg 11)
    (link : (entry.reg 1).toNat % 2 = 0)
    (extent : (⟨s.reg 2 + 224#64, 32⟩ : Region).Valid)
    (apart : ¬ (⟨s.reg 2 + 224#64, 32⟩ : Region).Contains (s.reg 18))
    (coordinates : Matches d (.valid (encodeCoordinates (readLimbs s.mem (s.reg 2 + 224#64)).value
      (readLimbs s.mem (s.reg 2 + 256#64)).value)))
    (saved : ∀ slot ∈ frameSlots,
      (published s).mem.read64 (s.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) = entry.reg slot.register) :
    ReturnedSuccess entry (executeWrapper successExitOps s) d := by
  rw [execute_exit]
  have p := publish_effect s
  have savedRegs (slot : FrameSlot) (present : slot ∈ frameSlots) :
      (published s).mem.read64 ((published s).reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) =
        entry.reg slot.register := by
    rw [p.stack]
    exact saved slot present
  obtain ⟨sp, ret, reg⟩ := restores (published s) entry.reg savedRegs link
  refine ⟨ret, ?_, (return_keeps_status _).trans p.status, reg, ?_⟩
  · exact sp.trans (by rw [p.stack, stack, BitVec.sub_add_cancel])
  · rw [← output, show (execute closeFrame (published s)).mem = _ from restore_memory (published s),
      published_bytes s extent apart]
    exact coordinates

set_option maxRecDepth 26000 in
theorem successful_user_exit {layout : TranslatedMemory} {base : Addr} {entry s : CPU} {m : RegisterMachine}
    (view : VirtualState layout m s) (native : WrapperReady layout base s successExitOps)
    (stack : s.reg 2 = entry.reg 2 - 400#64) (output : s.reg 18 = entry.reg 11)
    (link : (entry.reg 1).toNat % 2 = 0)
    (extent : (⟨s.reg 2 + 224#64, 32⟩ : Region).Valid)
    (apart : ¬ (⟨s.reg 2 + 224#64, 32⟩ : Region).Contains (s.reg 18))
    (coordinates : Matches d (.valid (encodeCoordinates (readLimbs s.mem (s.reg 2 + 224#64)).value
      (readLimbs s.mem (s.reg 2 + 256#64)).value)))
    (saved : ∀ slot ∈ frameSlots,
      (published s).mem.read64 (s.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) = entry.reg slot.register) :
    ∃ final out, WrapperUserExecution layout m s successExitOps final out ∧ ReturnedSuccess entry out d := by
  obtain ⟨final, run⟩ := wrapper_user_execution view native
  exact ⟨final, _, run, successful_exit_effect stack output link extent apart coordinates saved⟩

end Discv5.Imported.Secp256k1PublicKey.RISCV64
