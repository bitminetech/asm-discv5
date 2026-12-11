import ImportedProofs.Discv5RandomARM64.EnterLoop

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word wrapper_steps_trans restored_nonvolatile restored_pc restored_sp
  codeLoaded_through_cells frameMem savedRegister read64_eq_of_cells writeWords_word writeWords_canRead
  stack_address sp_mask_of_mod releaseState returned)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

def initialKey (s : State) : Reference.Key :=
  fun i => s.mem.read8 ((callerKeyRegion s).base + BitVec.ofNat 64 i.val)

theorem start_key {base sha copy : Word} {calls : BranchWords} {s : State}
    (entry : Entry base sha copy calls s) : keyBytes (loopStart s) = initialKey s := by
  let t := loopStart s
  have regs := loop_entry_registers s
  funext i
  have same : keyAddress t = (callerKeyRegion s).base := by
    change keyAddress (loopStart s) = _
    simp only [keyAddress,regs.root,callerKeyRegion]
  unfold keyBytes initialKey
  rw [show keyAddress (loopStart s) = _ from same,regs.memory]
  have hit := caller_region_contains_offset (⟨keyAddress (loopStart s),32⟩ : Region)
    (key_region_valid (loop_entry_authority entry)) i.val i.isLt
  have inside : (callerKeyRegion s).Contains ((callerKeyRegion s).base + BitVec.ofNat 64 i.val) := by
    simpa only [same,callerKeyRegion] using hit
  unfold Memory.read8
  rw [saved_outside s entry.reserve _ (fun h => entry.separate _ (.inl (save_area_inside entry.reserve h))
    (.inl inside))]

theorem start_counter {base sha copy : Word} {calls : BranchWords} {s : State}
    (entry : Entry base sha copy calls s) :
    (loopStart s).mem.read64 (counterAddress (loopStart s)) = s.mem.read64 (callerCounterRegion s).base := by
  have regs := loop_entry_registers s
  rw [show counterAddress (loopStart s) = (callerCounterRegion s).base by
    simp only [counterAddress,regs.root,callerCounterRegion],regs.memory]
  apply read64_eq_of_cells
  intro i
  have inside := caller_region_contains_offset (callerCounterRegion s)
    (caller_counter_valid entry.rootValid) i.val i.isLt
  exact saved_outside s entry.reserve _ (fun h => entry.stackCounter _ ⟨save_area_inside entry.reserve h,inside⟩)

theorem preservation_of_saved {base sha copy : Word} {calls : BranchWords} {s out : State}
    (entry : Entry base sha copy calls s) (result : LoopEffect base (loopStart s) out)
    (p : Word) (saved : (savedArea s).Contains p) :
    out.mem.cells p = (frameMem s 96#64).cells p := by
  have regs := loop_entry_registers s
  have k : counterRegion (loopStart s) = callerCounterRegion s := by
    simp only [counterRegion,counterAddress,regs.root,callerCounterRegion]
  have o : output (loopStart s) = callerOutputRegion s := by
    simp only [output,remaining,regs.destination,regs.length,callerOutputRegion]
  rw [← regs.memory]
  exact result.untouched p (saved_outside_scratch entry.reserve saved)
    (fun h => entry.stackCounter _ ⟨save_area_inside entry.reserve saved,k ▸ h⟩)
    (fun h => entry.stackOutput _ ⟨save_area_inside entry.reserve saved,o ▸ h⟩)

theorem release_address {base : Word} {s out : State} (result : LoopEffect base (loopStart s) out) :
    (releaseState out).sp = (savedArea s).base := by
  change out.sp + 96#64 = s.sp - 96#64
  rw [result.stack,(loop_entry_registers s).stack]
  bv_decide

theorem saved_for_release {base sha copy : Word} {calls : BranchWords} {s out : State}
    (entry : Entry base sha copy calls s) (result : LoopEffect base (loopStart s) out)
    (i : Fin 12) :
    out.mem.read64 ((releaseState out).sp + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
  rw [release_address result]
  trans (frameMem s 96#64).read64 ((savedArea s).base + BitVec.ofNat 64 (8 * i.val))
  · apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    apply preservation_of_saved entry result
    exact caller_region_contains_offset (savedArea s) (save_area_valid s entry.reserve) _
      (by change 8 * i.val + j.val < 96; have := i.isLt; have := j.isLt; omega)
  · unfold frameMem
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem read_for_release {base sha copy : Word} {calls : BranchWords} {s out : State}
    (entry : Entry base sha copy calls s) (result : LoopEffect base (loopStart s) out)
    (i : Fin 12) :
    out.mem.canRead ((releaseState out).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [release_address result]
  apply caller_region_read out.mem (savedArea s) (save_area_valid s entry.reserve)
    (off := 8 * i.val) (n := 8)
  · intro p hp
    unfold Memory.canRead Memory.allPerm Memory.allNoLazyFree Memory.perm Memory.isLazyFree
    rw [preservation_of_saved entry result p hp]
    change (frameMem s 96#64).canRead p 1 = true
    unfold frameMem
    exact writeWords_canRead _ _ _ _ _ _ (entry.stackRead p (save_area_inside entry.reserve hp))
  · change 8 * i.val + 8 ≤ 96
    have := i.isLt
    omega

theorem outside_loop_start {base sha copy : Word} {calls : BranchWords} {s out : State}
    (entry : Entry base sha copy calls s) (result : LoopEffect base (loopStart s) out)
    (p : Word) (noStack : ¬ (callerStackRegion s).Contains p)
    (noCounter : ¬ (callerCounterRegion s).Contains p) (noOutput : ¬ (callerOutputRegion s).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  have regs := loop_entry_registers s
  have k : counterRegion (loopStart s) = callerCounterRegion s := by
    simp only [counterRegion,counterAddress,regs.root,callerCounterRegion]
  have o : output (loopStart s) = callerOutputRegion s := by
    simp only [output,remaining,regs.destination,regs.length,callerOutputRegion]
  rw [result.untouched p (fun h => noStack (scratch_inside s h)) (k.symm ▸ noCounter) (o.symm ▸ noOutput),
    regs.memory]
  exact saved_outside s entry.reserve p (fun h => noStack (save_area_inside entry.reserve h))

theorem return_image_loaded {base sha copy : Word} {calls : BranchWords} {s out : State}
    (entry : Entry base sha copy calls s) (result : LoopEffect base (loopStart s) out) :
    (program base calls).CodeLoaded out.mem := by
  apply codeLoaded_through_cells entry.ownLoaded
  intro i hi
  change i < 184 at hi
  have inside := caller_region_contains_offset (wrapperImage base) entry.ownValid i hi
  have shared : (scope base sha copy s).shared (base + BitVec.ofNat 64 i) := .inr (.inl inside)
  exact outside_loop_start entry result _
    (fun h => entry.separate _ (.inl h) shared)
    (fun h => entry.separate _ (.inr (.inl h)) shared)
    (fun h => entry.separate _ (.inr (.inr h)) shared)

theorem final_steps {base sha copy : Word} {calls : BranchWords} {s out : State}
    (entry : Entry base sha copy calls s) (result : LoopEffect base (loopStart s) out) :
    Steps (program base calls) out (returned out) := by
  apply exit_steps result.pc result.live (return_image_loaded entry result)
  · apply beq_iff_eq.mpr
    change (releaseState out).sp &&& 15#64 = 0#64
    rw [release_address result]
    apply sp_mask_of_mod (s.writeReg64 .sp (s.sp - 96#64))
    change (s.sp - 96#64).toNat % 16 = 0
    have reserve := entry.reserve
    have aligned := entry.aligned
    rw [stack_address s 96 (by omega)]
    omega
  · exact read_for_release entry result

end Discv5.Random.ARM64
