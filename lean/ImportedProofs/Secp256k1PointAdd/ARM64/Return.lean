import ImportedProofs.Secp256k1PointAdd.ARM64.Publish

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.HMACSHA256.ARM64
  (restoreCode return_code restoreState restored_register decodedEvents frameMem savedRegister
   read64_eq_of_cells writeWords_word)

def unwind : List Arm64.Instr := address .sp .sp 448 :: restoreCode 96

theorem unwind_checked : checkStraightLine program 920 unwind = true := by decide +kernel

theorem local_alignment (s : Arm64.State) (aligned : s.spAligned = true) :
    (stack s).base &&& 15#64 = 0#64 := by
  change (s.sp - 544#64) &&& 15#64 = 0#64
  exact subtract_aligned _ _ (beq_iff_eq.mp aligned) (by decide)

theorem pop_effect (s : Arm64.State) :
    runDecoded [address .sp .sp 448] s = (s.writeReg64 .sp (s.sp + 448#64)).advancePC := by
  simp [address, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, addWithCarry64_add]
  rfl

structure Returned (s t : Arm64.State) : Prop where
  pc : t.pc = s.readReg64 .lr
  live : t.status = .Running
  sp : t.sp = s.sp
  registers : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : PlatformFrame s t

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
theorem unwind_at {base : Word} (inv : Invocation base) {initial s : Arm64.State}
    (atEnd : PublishState inv initial s (base + 920#64)) :
    let out := runDecoded unwind s
    LinkedExecution (images base) s (decodedEvents unwind s) out ∧ Returned inv.cpu out ∧
      out.mem = s.mem := by
  let popped := (s.writeReg64 .sp (s.sp + 448#64)).advancePC
  have poppedSP : popped.sp = (spillRegion inv.cpu).base := by
    change s.sp + 448#64 = _
    rw [atEnd.sp]
    rfl
  have poppedAligned : popped.spAligned = true := by
    change (popped.sp &&& 15#64 == 0#64) = true
    rw [poppedSP, spill_base, stack_alignment _ inv.aligned]
    rfl
  have read (i : Fin 12) : popped.mem.canRead (popped.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change s.mem.canRead (popped.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [poppedSP]
    have := i.isLt
    exact caller_region_read _ _ (spill_valid inv.stackValid)
      (fun p hp => atEnd.readable _ _ (inv.stackRead p (spill_inside inv.stackValid _ hp))) (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 96; omega)
  have model : runDecoded unwind s = restoreState popped 96 := by
    rw [show unwind = [address .sp .sp 448] ++ restoreCode 96 from rfl, run_append, pop_effect s]
    exact return_code popped 96 poppedAligned read
  have saved (i : Fin 12) : s.mem.read64 ((spillRegion inv.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      inv.cpu.readReg64 (savedRegister i.val) := by
    calc
      _ = (frameMem inv.cpu 96).read64 ((spillRegion inv.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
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
      exact atEnd.platform.trans (decoded_register_frame keepPlatform unwind s (by decide +kernel))
  have returned : Returned inv.cpu (runDecoded unwind s) := model.symm ▸ rc
  exact ⟨linked_fragment unwind_checked atEnd.pcAt (atEnd.loaded .wrapper) returned.live,
    returned, model.symm ▸ (show (restoreState popped 96).mem = s.mem from rfl)⟩

end Discv5.Imported.Secp256k1PointAdd.ARM64
