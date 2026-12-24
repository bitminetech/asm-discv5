import ImportedProofs.Secp256k1PointMul.ARM64.Publish

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.HMACSHA256.ARM64
  (restoreCode return_code restoreState restored_register decodedEvents frameMem savedRegister
   read64_eq_of_cells writeWords_word)

def unwind : List Arm64.Instr := address .sp .sp 288 :: restoreCode 96

theorem unwind_checked : checkStraightLine program 332 unwind = true := by decide +kernel

open Secp256k1PointDouble.ARM64 (pop_effect)

structure Returned (s t : Arm64.State) : Prop where
  pc : t.pc = s.readReg64 .lr
  live : t.status = .Running
  sp : t.sp = s.sp
  registers : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : t.readReg64 .x18 = s.readReg64 .x18

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem unwind_at {base : Word} (inv : Invocation base) {initial s : Arm64.State}
    (atEnd : PublishState inv initial s (base + 332#64)) :
    let out := runDecoded unwind s
    LinkedExecution (images base) s (decodedEvents unwind s) out ∧ Returned inv.cpu out ∧
      out.mem = s.mem := by
  let popped := (s.writeReg64 .sp (s.sp + 288#64)).advancePC
  have poppedSP : popped.sp = (spill inv.cpu).base := by
    change s.sp + 288#64 = _
    rw [atEnd.sp, spill_base, coreSP]
    bv_omega
  have poppedAligned : popped.spAligned = true := by
    change (popped.sp &&& 15#64 == 0#64) = true
    rw [poppedSP, spill_base, Secp256k1PointAdd.ARM64.stack_alignment _ inv.stackAligned]
    rfl
  have read (i : Fin 12) : popped.mem.canRead (popped.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change s.mem.canRead (popped.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [poppedSP]
    have := i.isLt
    exact caller_region_read _ _ (spill_valid inv.stackValid)
      (fun p hp => atEnd.readable _ _ (inv.stackRead p (spill_inside inv.stackValid _ hp))) (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 96; omega)
  have model : runDecoded unwind s = restoreState popped 96 := by
    rw [show unwind = [address .sp .sp 288] ++ restoreCode 96 from rfl, run_append, pop_effect s]
    exact return_code popped 96 poppedAligned read
  have saved (i : Fin 12) : s.mem.read64 ((spill inv.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      inv.cpu.readReg64 (savedRegister i.val) := by
    calc
      _ = (frameMem inv.cpu 96).read64 ((spill inv.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
        apply read64_eq_of_cells
        intro j
        apply atEnd.spills
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ (spill_valid inv.stackValid) _
          (by have := i.isLt; have := j.isLt; change 8 * i.val + j.val < 96; omega)
      _ = _ := by
        rw [spill_base]
        exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have rc : Returned inv.cpu (restoreState popped 96) := by
    refine ⟨?_, atEnd.live, ?_, ?_, ?_⟩
    · change s.mem.read64 (popped.sp + 8#64) = _
      rw [poppedSP]
      exact saved 1
    · change popped.sp + 96#64 = inv.cpu.sp
      rw [poppedSP, spill_base]
      bv_omega
    · intro i
      rw [restored_register, poppedSP]
      exact saved i
    · rw [← model]
      exact ((decoded_register_frame (fun r => r == 18) unwind s (by decide +kernel)).regs 18 rfl).trans atEnd.platform
  have returned : Returned inv.cpu (runDecoded unwind s) := model.symm ▸ rc
  exact ⟨wrapper_fragment unwind_checked atEnd.pcAt atEnd.loaded returned.live,
    returned, model.symm ▸ (show (restoreState popped 96).mem = s.mem from rfl)⟩

end Discv5.Imported.Secp256k1PointMul.ARM64
