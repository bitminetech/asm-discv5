import ImportedProofs.Discv5ChallengeNew.ARM64.Linear

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Baseline (Region CallAccess)
open Crypto.HMACSHA256 (regionSlice)
set_option maxRecDepth 14000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

theorem slot_access {s : State} {sha calls} (entry : Entry s sha calls)
    {off n : Nat} (fit : off + n ≤ 136) :
    DataGranted s sha ⟨true, challenge s + BitVec.ofNat 64 off, n⟩ := by
  intro j bound
  change j < n at bound
  change (scope s sha).exclusive (challenge s + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
  refine ⟨slotLoan s, by simp, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ entry.slotValid _ (by
    change off+j<136
    omega)

theorem clock_access {s : State} {sha calls} (entry : Entry s sha calls) :
    DataGranted s sha ⟨false, clockAddress s, 8⟩ := by
  intro j bound
  have member : clockBytes s ∈ dataRegions s := by simp [dataRegions]
  exact .inl (shared_data member (caller_region_contains_offset _ (entry.readValid _ member) j bound))

theorem first_draw_data {s v : State} {sha calls} (entry : Entry s sha calls)
    (phase : Phase s v 76) :
    ∀ e ∈ decodedEvents firstDrawCode v, ∀ a ∈ e.accesses, DataGranted s sha a := by
  have r := phase.mem.keepsSharedRead entry (r := clockBytes s) (by simp [dataRegions])
    (n := 8) (by change 8 ≤ 8; decide)
  change v.mem.canRead (clockAddress s) 8 = true at r
  have ready : v.mem.canRead (v.readReg64 .x28 + 24#64) 8 = true := by
    rw [phase.x28]
    exact r
  intro e heard a inside
  simp only [firstDrawCode, decodedEvents, List.mem_cons, List.not_mem_nil, or_false] at heard
  rcases heard with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instructionObservation, dataAccesses, add, mov, literal, List.mem_cons, List.not_mem_nil, or_false] at inside
  · subst a
    change DataGranted s sha ⟨false, v.readReg64 .x28 + 24#64, 8⟩
    rw [phase.x28]
    exact clock_access entry
  · subst a
    have h19 : (execute (add .x9 .x9 1)
      (execute (.ldr .W64 .X64 false .x9 (.Offset .x28 24)) v)).readReg64 .x19 =
        v.readReg64 .x19 := by
      simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read, Reg.x28] at ready
      simp (config := {decide := true}) [add, execute, execInstWithSvc, execLdr, execAddSubImm,
        State.readReg64, State.readReg, RegFile.read, RegFile.write, State.writeReg, State.writeReg64,
        State.setStatus, State.advancePC, State.setPC, checkRegSPAligned, checkAddrSPAligned, evalAddrMode,
        AddrMode.baseReg, MemWidth.bytes, Reg.x19, Reg.x28, Reg.x9, ready]
      split <;> simp [State.setPState]
    change DataGranted s sha ⟨true, (execute (add .x9 .x9 1)
      (execute (.ldr .W64 .X64 false .x9 (.Offset .x28 24)) v)).readReg64 .x19 + 64#64, 8⟩
    rw [h19, phase.x19]
    exact slot_access entry (off := 64) (by decide)

theorem nonce_data {s v : State} {sha calls} (entry : Entry s sha calls)
    (pointer : v.readReg64 .x0 = challenge s + 94#64)
    (w0 : v.mem.canWrite (v.readReg64 .x0) 1 = true)
    (w1 : v.mem.canWrite (v.readReg64 .x0 + 1#64) 1 = true) :
    ∀ e ∈ decodedEvents nonceCode v, ∀ a ∈ e.accesses, DataGranted s sha a := by
  rw [pointer] at w0 w1
  rw [BitVec.add_assoc] at w1
  intro e heard a inside
  simp only [nonceCode, decodedEvents, List.mem_cons, List.not_mem_nil, or_false] at heard
  rcases heard with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instructionObservation, dataAccesses, strb, add, literal,
    List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals subst a
  all_goals
    simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read] at w0 w1 pointer
    simp (config := {decide := true}) [evalAddrMode, AddrMode.baseReg, MemWidth.bytes, execute,
      execInstWithSvc, execMoveWide, execStr, checkAddrSPAligned, checkRegSPAligned, Memory.writeSized,
      MemWidth.bytes, State.readReg64, State.readReg, State.setMem, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, RegFile.write, RegFile.read, canWrite_write8, w0, w1, pointer,
      BitVec.add_assoc, Reg.x9]
  · exact slot_access entry (off := 94) (n := 1) (by decide)
  · exact slot_access entry (off := 95) (n := 1) (by decide)
  · exact slot_access entry (off := 96) (n := 1) (by decide)

theorem second_draw_data {s v : State} {sha calls} (entry : Entry s sha calls)
    (pointer : v.readReg64 .x0 = challenge s + 109#64)
    (w0 : v.mem.canWrite (v.readReg64 .x0) 1 = true) :
    ∀ e ∈ decodedEvents secondDrawCode v, ∀ a ∈ e.accesses, DataGranted s sha a := by
  rw [pointer] at w0
  intro e heard a inside
  simp only [secondDrawCode, decodedEvents, List.mem_cons, List.not_mem_nil, or_false] at heard
  rcases heard with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instructionObservation, dataAccesses, strb, mov, literal,
    List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals subst a
  all_goals
    simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read] at w0 pointer
    simp (config := {decide := true}) [evalAddrMode, AddrMode.baseReg, MemWidth.bytes, execute,
      execInstWithSvc, execMoveWide, execStr, checkAddrSPAligned, checkRegSPAligned, Memory.writeSized,
      MemWidth.bytes, State.readReg64, State.readReg, State.setMem, State.advancePC, State.setPC,
      State.writeReg, State.writeReg64, RegFile.write, RegFile.read, canWrite_write8, w0, pointer,
      BitVec.add_assoc, Reg.x9]
  · exact slot_access entry (off := 109) (n := 1) (by decide)
  · exact slot_access entry (off := 110) (n := 1) (by decide)

theorem frame_access {s : State} {sha calls} (entry : Entry s sha calls)
    {off n : Nat} (fit : off + n ≤ 96) (write : Bool) :
    DataGranted s sha ⟨write, (frameLoan s).base + BitVec.ofNat 64 off, n⟩ := by
  intro j bound
  change j < n at bound
  have claim : (scope s sha).exclusive ((frameLoan s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    refine ⟨stackBytes s, by simp, frame_inside entry ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _
      (Crypto.HMACSHA256.stackRegion_valid s.sp 96 (by have := entry.frameAvailable; omega)) _ (by
        change off+j<96
        omega)
  cases write
  · exact .inr claim
  · exact claim

private theorem sp_read (q : State) : q.readReg64 .sp = q.sp := rfl

theorem load_stack_kept (v : State) (o : Word) (r q : BitVec 5) :
    (execute (.ldp .W64 false (.gpr r) (.gpr q) (.Offset .sp o)) v).sp = v.sp := by
  simp [execute, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned, evalAddrMode,
    AddrMode.baseReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setStatus,
    State.setMem, apply_ite State.sp]

theorem leave_data {s v : State} {sha calls} (entry : Entry s sha calls)
    (stack : v.sp = s.sp - 96#64) :
    ∀ e ∈ decodedEvents leaveCode v, ∀ a ∈ e.accesses, DataGranted s sha a := by
  intro e heard a inside
  simp only [leaveCode, decodedEvents, List.mem_cons, List.not_mem_nil, or_false] at heard
  rcases heard with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instructionObservation, dataAccesses, evalAddrMode, MemWidth.bytes,
    List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals rcases inside with rfl | rfl
  all_goals simp only [sp_read, Bool.false_eq_true, if_false, MemWidth.bytes, Reg.x27, Reg.x28, Reg.x25, Reg.x26, Reg.x23, Reg.x24, Reg.x21, Reg.x22,
    Reg.x19, Reg.x20, load_stack_kept, stack, BitVec.add_assoc]
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 80) (n := 8) (by decide) false
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 88) (n := 8) (by decide) false
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 64) (n := 8) (by decide) false
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 72) (n := 8) (by decide) false
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 48) (n := 8) (by decide) false
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 56) (n := 8) (by decide) false
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 32) (n := 8) (by decide) false
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 40) (n := 8) (by decide) false
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 16) (n := 8) (by decide) false
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 24) (n := 8) (by decide) false
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 0) (n := 8) (by decide) false
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 8) (n := 8) (by decide) false

theorem decodedEvents_append (x y : List Instr) (a : State) :
    decodedEvents (x ++ y) a = decodedEvents x a ++ decodedEvents y (runDecoded x a) := by
  induction x generalizing a with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.cons_append, decodedEvents, runDecoded]
    rw [ih]
    rfl

theorem setup_arguments_data {s : State} {sha calls} (entry : Entry s sha calls) :
    ∀ e ∈ decodedEvents setupArguments (Discv5.Reseed.ARM64.enteredState s 96#64),
      ∀ a ∈ e.accesses, DataGranted s sha a := by
  intro e heard a inside
  simp only [setupArguments, decodedEvents, List.mem_cons, List.not_mem_nil, or_false] at heard
  rcases heard with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instructionObservation, dataAccesses, mov, add, literal, List.mem_cons,
    List.not_mem_nil, or_false] at inside
  subst a
  have region : rootBytes s ∈ dataRegions s := by simp [dataRegions]
  have granted : DataGranted s sha ⟨false, rootAddress s, 8⟩ := by
    intro j bound
    exact .inl (shared_data region (caller_region_contains_offset _ (entry.readValid _ region) j bound))
  simpa (config := {decide := true}) [rootAddress, scratch, execute, execInstWithSvc, execLogicalShift,
    evalLogical, shiftVal, shift64, evalAddrMode, MemWidth.bytes, State.readReg64, State.readReg,
    State.writeReg64, State.writeReg, State.setPC, State.advancePC, State.setMem,
    RegFile.read, RegFile.write, Discv5.Reseed.ARM64.enteredState, Reg.x19, Reg.x28, Reg.x29] using granted

theorem stp_offset_kept (v : State) (o : Word) (r q : Reg) :
    (execute (.stp .W64 r q (.Offset .sp o)) v).sp = v.sp := by
  simp [execute, execInstWithSvc, execStp, checkAddrSPAligned, checkRegSPAligned, evalAddrMode,
    AddrMode.baseReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setStatus,
    State.setMem, apply_ite State.sp]

theorem add_frame_kept (v : State) :
    (execute (.addSubImm .W64 .ADD .x29 .sp 0#12 false) v).sp = v.sp := by
  simp (config := {decide := true}) [add, execute, execInstWithSvc, execAddSubImm, evalAddSub,
    State.setPState, State.writeReg, State.writeReg64, State.advancePC, State.setPC, Reg.x29]

theorem save_first_stack {s : State} {sha calls} (entry : Entry s sha calls) :
    (execute (.stp .W64 .x29 .lr (.PreIndex .sp (-96#64))) s).sp = s.sp - 96#64 := by
  have w0 : s.mem.canWrite (s.sp - 96#64) 8 = true := by simpa using saved_writable entry ⟨0, by decide⟩
  have w1 : s.mem.canWrite (s.sp - 96#64 + 8#64) 8 = true := saved_writable entry ⟨1, by decide⟩
  have aligned : s.spAligned = true :=
    beq_iff_eq.mpr (Discv5.Reseed.ARM64.sp_mask_of_mod s entry.stackAligned)
  have before : (s.sp - 96#64) &&& 15#64 = 0#64 := by
    apply Discv5.Reseed.ARM64.sp_mask_of_mod (s.writeReg64 .sp (s.sp - 96#64))
    change (s.sp - 96#64).toNat % 16 = 0
    rw [Discv5.Reseed.ARM64.stack_address s 96 (by have := entry.frameAvailable; omega)]
    have := entry.stackAligned
    omega
  rw [BitVec.sub_eq_add_neg] at before w0 w1
  change s.mem.canWrite (s.sp + 18446744073709551520#64) 8 = true at w0
  change s.mem.canWrite (s.sp + 18446744073709551520#64 + 8#64) 8 = true at w1
  simp (config := {decide := true}) [execute, execInstWithSvc, execStp, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes, State.readReg64,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setMem,
    aligned, BitVec.sub_eq_add_neg, before, w0, w1]

theorem setup_save_data {s : State} {sha calls} (entry : Entry s sha calls) :
    ∀ e ∈ decodedEvents (Discv5.Reseed.ARM64.saveCode 96#64) s,
      ∀ a ∈ e.accesses, DataGranted s sha a := by
  have down := save_first_stack entry
  have downAdd : (execute (.addSubImm .W64 .ADD .x29 .sp 0#12 false)
      (execute (.stp .W64 .x29 .lr (.PreIndex .sp (-96#64))) s)).sp = s.sp - 96#64 := by
    exact (add_frame_kept _).trans down
  intro e heard a inside
  simp only [Discv5.Reseed.ARM64.saveCode, decodedEvents, List.mem_cons, List.not_mem_nil, or_false] at heard
  rcases heard with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instructionObservation, dataAccesses, evalAddrMode, MemWidth.bytes,
    List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals rcases inside with rfl | rfl
  all_goals simp only [sp_read, stp_offset_kept,
    downAdd, down, show s.sp + (-96#64) = s.sp - 96#64 by bv_omega, BitVec.add_assoc]
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 0) (n := 8) (by decide) true
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 8) (n := 8) (by decide) true
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 16) (n := 8) (by decide) true
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 24) (n := 8) (by decide) true
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 32) (n := 8) (by decide) true
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 40) (n := 8) (by decide) true
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 48) (n := 8) (by decide) true
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 56) (n := 8) (by decide) true
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 64) (n := 8) (by decide) true
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 72) (n := 8) (by decide) true
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 80) (n := 8) (by decide) true
  · simpa only [frameLoan, BitVec.add_zero] using frame_access entry (off := 88) (n := 8) (by decide) true

theorem setup_data {s : State} {sha calls} (entry : Entry s sha calls) :
    ∀ e ∈ decodedEvents setupCode s, ∀ a ∈ e.accesses, DataGranted s sha a := by
  rw [setup_prefix, decodedEvents_append, entered_run entry]
  intro e seen
  rcases List.mem_append.mp seen with early | late
  · exact setup_save_data entry e early
  · exact setup_arguments_data entry e late

end Discv5.ChallengeNew.ARM64
