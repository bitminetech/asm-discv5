import ImportedProofs.Discv5RandomARM64.Loop
import ImportedProofs.Discv5RandomARM64.Frame

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word beforeBody beforeBody_key beforeBody_entropy enteredState frameMem
  savePrefix save_prefix_run sp_mask_of_mod stack_address writeWords_outside writeWords_canRead
  writeWords_canWrite codeLoaded_through_cells)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def callerStackRegion (s : State) : Region := ⟨s.sp - 608#64,608⟩
def savedArea (s : State) : Region := ⟨s.sp - 96#64,96⟩
def callerOutputRegion (s : State) : Region := ⟨s.readReg64 .x1,(s.readReg64 .x2).toNat⟩
def callerCounterRegion (s : State) : Region := ⟨s.readReg64 .x0 + 144#64,8⟩
def callerKeyRegion (s : State) : Region := ⟨s.readReg64 .x0 + 112#64,32⟩

def scope (base sha copy : Word) (s : State) : BorrowScope where
  shared p := (callerKeyRegion s).Contains p ∨ (wrapperImage base).Contains p ∨
    (callerImage sha).Contains p ∨ (copyImage copy).Contains p
  exclusive p := (callerStackRegion s).Contains p ∨ (callerCounterRegion s).Contains p ∨
    (callerOutputRegion s).Contains p

structure Entry (base sha copy : Word) (calls : BranchWords) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  aligned : s.sp.toNat % 16 = 0
  reserve : 608 ≤ s.sp.toNat
  rootValid : (⟨s.readReg64 .x0,152⟩ : Region).Valid
  outputValid : (callerOutputRegion s).Valid
  ownValid : (wrapperImage base).Valid
  shaValid : (callerImage sha).Valid
  copyValid : (copyImage copy).Valid
  separate : ∀ p, (scope base sha copy s).exclusive p → ¬ (scope base sha copy s).shared p
  stackCounter : (callerStackRegion s).Disjoint (callerCounterRegion s)
  stackOutput : (callerStackRegion s).Disjoint (callerOutputRegion s)
  counterOutput : (callerCounterRegion s).Disjoint (callerOutputRegion s)
  wrapperCopy : (wrapperImage base).Disjoint (copyImage copy)
  keyRead : ∀ p, (callerKeyRegion s).Contains p → s.mem.canRead p 1 = true
  counterRead : ∀ p, (callerCounterRegion s).Contains p → s.mem.canRead p 1 = true
  counterWrite : ∀ p, (callerCounterRegion s).Contains p → s.mem.canWrite p 1 = true
  stackRead : ∀ p, (callerStackRegion s).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (callerStackRegion s).Contains p → s.mem.canWrite p 1 = true
  outputWrite : ∀ p, (callerOutputRegion s).Contains p → s.mem.canWrite p 1 = true
  ownLoaded : (program base calls).CodeLoaded s.mem
  shaLoaded : (Crypto.ARM64.Imported.program sha).CodeLoaded s.mem
  copyLoaded : Discv5.Copy.ARM64.ImageLoaded copy s.mem
  relocated : Relocations base sha copy calls

structure LoopEntryRegisters (s : State) : Prop where
  stack : (loopStart s).sp = s.sp - 192#64
  root : (loopStart s).readReg64 .x19 = s.readReg64 .x0
  destination : (loopStart s).readReg64 .x20 = s.readReg64 .x1
  length : (loopStart s).readReg64 .x21 = s.readReg64 .x2
  live : (loopStart s).status = s.status
  memory : (loopStart s).mem = frameMem s 96#64

theorem loop_entry_registers (s : State) : LoopEntryRegisters s := by
  refine ⟨rfl,?_,?_,?_,rfl,rfl⟩
  · simpa (config := {decide := true}) [loopStart,moveArguments, Reg.x19,Reg.x20,Reg.x21] using beforeBody_key s
  · simp (config := {decide := true}) [loopStart,moveArguments,beforeBody,enteredState,
      Reg.x1,Reg.x19,Reg.x20,Reg.x21,Reg.x29]
  · simp (config := {decide := true}) [loopStart,moveArguments,beforeBody,enteredState,
      Reg.x2,Reg.x19,Reg.x20,Reg.x21,Reg.x29]

theorem save_area_valid (s : State) (reserve : 608 ≤ s.sp.toNat) : (savedArea s).Valid := by
  have cap := s.sp.isLt
  change (s.sp - 96#64).toNat + 96 ≤ 2^64
  rw [stack_address s 96 (by omega)]
  omega

theorem save_area_inside {s : State} (reserve : 608 ≤ s.sp.toNat) {p : Word}
    (inside : (savedArea s).Contains p) : (callerStackRegion s).Contains p := by
  change (s.sp - 96#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 96#64).toNat + 96 at inside
  change (s.sp - 608#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 608#64).toNat + 608
  rw [stack_address s 96 (by omega)] at inside
  rw [stack_address s 608 reserve]
  omega

theorem entry_save {base sha copy : Word} {calls : BranchWords} {s : State}
    (entry : Entry base sha copy calls s) :
    runWords (savePrefix 0) s = some (enteredState s 96) := by
  have reserve := entry.reserve
  have aligned := entry.aligned
  apply save_prefix_run
  · exact beq_iff_eq.mpr (sp_mask_of_mod s aligned)
  · apply sp_mask_of_mod (s.writeReg64 .sp (s.sp - 96#64))
    change (s.sp - 96#64).toNat % 16 = 0
    rw [stack_address s 96 (by omega)]
    omega
  · intro i
    exact caller_region_write s.mem (savedArea s) (save_area_valid s reserve)
      (fun p hp => entry.stackWrite p (save_area_inside reserve hp)) (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

theorem saved_outside (s : State) (reserve : 608 ≤ s.sp.toNat) (p : Word)
    (outside : ¬ (savedArea s).Contains p) :
    (frameMem s 96#64).cells p = s.mem.cells p := by
  apply writeWords_outside
  exact caller_outside_delta (savedArea s) (save_area_valid s reserve) p outside

theorem save_preserves_own {base sha copy : Word} {calls : BranchWords} {s : State}
    (entry : Entry base sha copy calls s) : (program base calls).CodeLoaded (frameMem s 96#64) := by
  apply codeLoaded_through_cells entry.ownLoaded
  intro i hi
  change i < 184 at hi
  have hit := caller_region_contains_offset (wrapperImage base) entry.ownValid i hi
  exact saved_outside s entry.reserve _ (fun h => entry.separate _ (.inl (save_area_inside entry.reserve h))
    (.inr (.inl hit)))

theorem initial_steps {base sha copy : Word} {calls : BranchWords} {s : State}
    (entry : Entry base sha copy calls s) :
    Steps (program base calls) s (loopStart s) ∧ (loopStart s).pc = base + 44#64 :=
  entry_steps entry.pc entry.running entry.ownLoaded (save_preserves_own entry) (entry_save entry)

end Discv5.Random.ARM64
