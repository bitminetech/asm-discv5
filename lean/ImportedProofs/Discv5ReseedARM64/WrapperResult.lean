import ImportedProofs.Discv5ReseedARM64.ChildPermission
import ImportedProofs.Discv5ReseedARM64.WrapperPrefix
import ImportedProofs.Discv5ReseedARM64.WrapperRestore

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Discv5.ARM64.SHA256

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem child_preserves_cell {base target : Word} {branch : BitVec 32} {s after : State}
    {fpcr : BitVec 32} {observations : List InstructionObservation}
    (entry : Entry base target branch s)
    (called : LinkedCall target (childState s target) (message s) 88 fpcr after observations)
    (addr : Word) (outsideStack : ¬ (childStack s).Contains addr)
    (outsideKey : ¬ (keyRegion s).Contains addr) :
    after.mem.cells addr = (childState s target).mem.cells addr := by
  obtain ⟨sp, _, output, _, _, _⟩ := child_registers entry
  apply called.frame addr
  · rw [entryStack, sp, child_stack_base]
    exact caller_outside_delta _ (frame_valid entry (by decide) (by decide)) addr outsideStack
  · rw [output]
    exact caller_outside_delta _ (key_region_valid entry) addr outsideKey

theorem child_output_frame {base target : Word} {branch : BitVec 32} {s after : State}
    {fpcr : BitVec 32} {observations : List InstructionObservation}
    (entry : Entry base target branch s)
    (called : LinkedCall target (childState s target) (message s) 88 fpcr after observations)
    (addr : Word) (outsideStack : ¬ (stackRegion s).Contains addr)
    (outsideKey : ¬ (keyRegion s).Contains addr) :
    after.mem.cells addr = s.mem.cells addr := by
  rw [child_preserves_cell entry called addr
    (fun h => outsideStack (local_stack_in entry 608 416 (by decide) (by decide) addr h)) outsideKey,
    child_frame_full entry addr outsideStack]

theorem save_disjoint {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (addr : Word) (saved : (saveRegion s).Contains addr) :
    ¬ (childStack s).Contains addr ∧ ¬ (scratchRegion s).Contains addr := by
  have reserve := entry.stackReserve
  change (s.sp - 96#64).toNat ≤ addr.toNat ∧ addr.toNat < (s.sp - 96#64).toNat + 96 at saved
  rw [stack_address s 96 (by omega)] at saved
  constructor
  · intro inside
    change (s.sp - 608#64).toNat ≤ addr.toNat ∧ addr.toNat < (s.sp - 608#64).toNat + 416 at inside
    rw [stack_address s 608 reserve] at inside
    omega
  · intro inside
    change (s.sp - 192#64).toNat ≤ addr.toNat ∧ addr.toNat < (s.sp - 192#64).toNat + 88 at inside
    rw [stack_address s 192 (by omega)] at inside
    omega

theorem saved_cell {base target : Word} {branch : BitVec 32} {s after : State}
    {fpcr : BitVec 32} {observations : List InstructionObservation}
    (entry : Entry base target branch s)
    (called : LinkedCall target (childState s target) (message s) 88 fpcr after observations)
    (addr : Word) (saved : (saveRegion s).Contains addr) :
    after.mem.cells addr = (frameMem s 96#64).cells addr := by
  obtain ⟨noStack, noScratch⟩ := save_disjoint entry addr saved
  have noKey : ¬ (keyRegion s).Contains addr := fun inside =>
    entry.stackState _ ⟨local_stack_in entry 96 96 (by decide) (by decide) addr saved,
      key_inside_state entry addr inside⟩
  rw [child_preserves_cell entry called addr noStack noKey, child_frame entry addr noScratch, beforeBody_mem]
  rfl

theorem released_stack {base target : Word} {branch : BitVec 32} {s after : State}
    {fpcr : BitVec 32} {observations : List InstructionObservation}
    (entry : Entry base target branch s)
    (called : LinkedCall target (childState s target) (message s) 88 fpcr after observations) :
    (releaseState after).sp = s.sp - 96#64 := by
  change after.sp + 96#64 = _
  rw [called.abi.stack, (child_registers entry).1]
  unfold privateSP localStackBytes
  bv_decide

theorem child_loaded_wrapper {base target : Word} {branch : BitVec 32} {s after : State}
    {fpcr : BitVec 32} {observations : List InstructionObservation}
    (entry : Entry base target branch s)
    (called : LinkedCall target (childState s target) (message s) 88 fpcr after observations) :
    (wrapper base branch).CodeLoaded after.mem := by
  apply codeLoaded_through_cells entry.code
  intro i bound
  change i < 136 at bound
  have inside := caller_region_contains_offset _ entry.ownCodeValid i bound
  apply child_output_frame entry called
  · exact fun h => entry.stackCode _ ⟨h, inside⟩
  · exact fun h => entry.stateCode _ ⟨key_inside_state entry _ h, inside⟩

theorem saved_read {base target : Word} {branch : BitVec 32} {s after : State}
    {fpcr : BitVec 32} {observations : List InstructionObservation}
    (entry : Entry base target branch s)
    (called : LinkedCall target (childState s target) (message s) 88 fpcr after observations)
    (i : Fin 12) : after.mem.canRead ((releaseState after).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [released_stack entry called]
  have valid : (saveRegion s).Valid := frame_valid entry (by decide) (by decide)
  change after.mem.canRead ((saveRegion s).base + BitVec.ofNat 64 (8 * i.val)) 8 = true
  refine caller_region_read _ _ valid (fun p within => ?_) _ _ (by change _ ≤ 96; have := i.isLt; omega)
  unfold Arm64.Memory.canRead Arm64.Memory.allPerm Arm64.Memory.allNoLazyFree
    Arm64.Memory.perm Arm64.Memory.isLazyFree
  rw [saved_cell entry called p within]
  change (frameMem s 96#64).canRead p 1 = true
  unfold frameMem
  exact writeWords_canRead _ _ _ _ _ _ (entry.stackRead p
    (local_stack_in entry 96 96 (by decide) (by decide) p within))

theorem saved_word {base target : Word} {branch : BitVec 32} {s after : State}
    {fpcr : BitVec 32} {observations : List InstructionObservation}
    (entry : Entry base target branch s)
    (called : LinkedCall target (childState s target) (message s) 88 fpcr after observations)
    (i : Fin 12) :
    after.mem.read64 ((releaseState after).sp + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
  rw [released_stack entry called]
  trans (frameMem s 96#64).read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val))
  · apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply saved_cell entry called
    exact caller_region_contains_offset _ (frame_valid entry (by decide) (by decide)) _
      (by change 8 * i.val + j.val < 96; have := i.isLt; have := j.isLt; omega)
  · unfold frameMem
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)

theorem return_steps {base target : Word} {branch : BitVec 32} {s after : State}
    {fpcr : BitVec 32} {observations : List InstructionObservation}
    (entry : Entry base target branch s)
    (called : LinkedCall target (childState s target) (message s) 88 fpcr after observations) :
    Steps (wrapper base branch) after (returned after) := by
  have sp := released_stack entry called
  have aligned : (releaseState after).spAligned = true := by
    change (((releaseState after).sp &&& 15#64) == 0#64) = true
    rw [sp]
    apply beq_iff_eq.mpr
    exact aligned_stack_delta entry 96 (by decide) (by decide)
  exact restore_steps base branch after (child_loaded_wrapper entry called)
    (called.returnAddress.trans (child_registers entry).2.2.2.1)
    called.running aligned (saved_read entry called)

theorem child_x18 {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) :
    (childState s target).readReg64 .x18 = s.readReg64 .x18 := by
  have stage := (payload_staged _ (payload_access entry)).x18
  have beforeStable : (beforeBody s).readReg64 .x18 = s.readReg64 .x18 := by
    simp (config := { decide := true }) [beforeBody, enteredState, Reg.x18, Reg.x19, Reg.x29]
  have last : (childState s target).readReg64 .x18 = (withPayload (beforeBody s)).readReg64 .x18 := by
    simp (config := { decide := true }) [childState, linkState, atCall, setArguments, Reg.x18, Reg.x30, Reg.x0, Reg.x1]
  exact last.trans (stage.trans beforeStable)

theorem child_stable {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) : returnStable (childState s target) = returnStable s := by
  have stage := (payload_staged _ (payload_access entry)).stable
  have beforeStable : returnStable (beforeBody s) = returnStable s := by
    simp [beforeBody, enteredState, Reg.x19, Reg.x29]
  have last : returnStable (childState s target) = returnStable (withPayload (beforeBody s)) := by
    simp [childState, linkState, atCall, setArguments, Reg.x30, Reg.x0, Reg.x1]
  exact last.trans (stage.trans beforeStable)

theorem reseed_abi {base target : Word} {branch : BitVec 32} {s after : State}
    {fpcr : BitVec 32} {observations : List InstructionObservation}
    (entry : Entry base target branch s)
    (called : LinkedCall target (childState s target) (message s) 88 fpcr after observations) :
    ModeledCPUABI s (returned after) := by
  have saved := saved_word entry called
  have x18 := (called.abi.x18_to_x30 ⟨18, by decide⟩ (by decide)).trans (child_x18 entry)
  have stack : (returned after).sp = s.sp := by
    rw [restored_sp, called.abi.stack, (child_registers entry).1]
    unfold privateSP localStackBytes
    bv_decide
  have stable := child_stable entry
  refine ⟨restored_nonvolatile _ _ x18 saved, stack, ?_, ?_, ?_⟩
  · have h := congrArg State.vregs stable
    exact called.abi.vectors.trans h
  · have h := congrArg State.fpsr stable
    exact called.abi.fpsr.trans h
  · have h := congrArg State.tpidrEl0 stable
    exact called.abi.threadPointer.trans h

structure SerialReseed (base target : Word) (branch : BitVec 32) (s out : State)
    (fpcr : BitVec 32) (observations : List InstructionObservation) : Prop where
  steps : Steps (wrapper base branch) s out
  running : out.status = .Running
  returnAddress : out.pc = s.readReg64 .x30
  status : out.readReg64 .x0 = 0#64
  abi : ModeledCPUABI s out
  key : memoryBytes32 out.mem (keyAddress s) = (reference (initialKey s) (initialEntropy s)).map UInt8.toBitVec
  footprint : ∀ p, ¬ (stackRegion s).Contains p → ¬ (keyRegion s).Contains p →
    out.mem.cells p = s.mem.cells p
  importedTrace : ∃ after, out = returned after ∧ LinkedCall target (childState s target) (message s) 88 fpcr after observations

theorem serial_reseed {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (fpcr : BitVec 32) :
    ∃ out observations, SerialReseed base target branch s out fpcr observations := by
  obtain ⟨after, observations, called⟩ := sha_linked_call target (childState s target) (message s) 88 fpcr
    (child_permissions entry) (child_loaded entry)
  refine ⟨returned after, observations,
    { steps := wrapper_steps_trans (prefix_steps entry) (.step (bl_steps entry) (wrapper_steps_trans
        (imported_steps_on_wrapper base target branch called.actualSteps) (return_steps entry called)))
      running := called.running
      returnAddress := saved_word entry called ⟨1, by decide⟩
      status := (restored_x0 after).trans called.status
      abi := reseed_abi entry called
      key := ?_
      footprint := fun p noStack noKey => child_output_frame entry called p noStack noKey
      importedTrace := ⟨after, rfl, called⟩ }⟩
  rw [restored_memory, ← (child_registers entry).2.2.1]
  exact called.digest


end Discv5.Reseed.ARM64
