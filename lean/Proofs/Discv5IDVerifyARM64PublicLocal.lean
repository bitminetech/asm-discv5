import Proofs.Discv5IDVerifyARM64LocalData

namespace Discv5.IDVerify.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode restoreCode enteredState enter_code)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.Hash.ARM64 (observation linear observed_save saveTrace)
open Crypto.Keccak256.ARM64 (trace)

def LinearRegisterStep (op : Instr) : Prop :=
  ∀ s, instructionObservation op s = linear s.pc s.sp

theorem linear_events {ops : List Instr} (regular : ∀ op ∈ ops, LinearRegisterStep op)
    {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents ops s = decodedEvents ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons op rest ih =>
    have first := regular op List.mem_cons_self
    have afterPC : (execInstWithSvc noSyscalls op s).pc = (execInstWithSvc noSyscalls op t).pc := by
      have left := congrArg InstructionObservation.nextPC (first s)
      have right := congrArg InstructionObservation.nextPC (first t)
      exact left.trans ((congrArg (· + 4#64) pc).trans right.symm)
    have afterSP : (execInstWithSvc noSyscalls op s).sp = (execInstWithSvc noSyscalls op t).sp := by
      have left := congrArg InstructionObservation.nextSP (first s)
      have right := congrArg InstructionObservation.nextSP (first t)
      exact left.trans (sp.trans right.symm)
    rw [decodedEvents, decodedEvents, first s, first t, pc, sp,
      ih (fun i h => regular i (List.mem_cons_of_mem _ h)) afterPC afterSP]

private theorem move_linear (n m : BitVec 5) : LinearRegisterStep (mov (.gpr n) (.gpr m)) := by
  intro s
  unfold instructionObservation
  change observation s.pc (runDecoded [mov (.gpr n) (.gpr m)] s).pc s.sp
      (runDecoded [mov (.gpr n) (.gpr m)] s).sp = linear s.pc s.sp
  rw [move_effect]
  unfold State.writeReg64
  split <;> rfl

private theorem address_linear (n : BitVec 5) (r : Reg) (k : BitVec 12) :
    LinearRegisterStep (address (.gpr n) r k) := by
  intro s
  unfold instructionObservation
  change observation s.pc (runDecoded [address (.gpr n) r k] s).pc s.sp
      (runDecoded [address (.gpr n) r k] s).sp = linear s.pc s.sp
  rw [address_effect]
  unfold State.writeReg64
  split <;> rfl

private theorem imm_linear (n : BitVec 5) (k : BitVec 16) :
    LinearRegisterStep (.moveWide .W64 .MOVZ (.gpr n) k 0) := by
  intro s
  simp only [instructionObservation, execInstWithSvc, execMoveWide, State.writeReg, State.writeReg64]
  split <;> rfl

theorem small_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) (source : BitVec 5)
    (n : BitVec 16) :
    decodedEvents [mov .x1 (.gpr source), .moveWide .W64 .MOVZ .x2 n 0] s =
      decodedEvents [mov .x1 (.gpr source), .moveWide .W64 .MOVZ .x2 n 0] t := by
  apply linear_events _ pc sp
  intro op member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact move_linear _ _
  · exact imm_linear _ _

theorem hash_setup_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents hashCode s = decodedEvents hashCode t := by
  apply linear_events _ pc sp
  intro op member
  simp only [hashCode, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact address_linear _ _ _
  · exact imm_linear _ _
  · exact address_linear _ _ _
  · exact imm_linear _ _

theorem verify_setup_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents verifyCode s = decodedEvents verifyCode t := by
  apply linear_events _ pc sp
  intro op member
  simp only [verifyCode, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact move_linear _ _
  · exact address_linear _ _ _
  · exact address_linear _ _ _
  · exact move_linear _ _

private theorem adr_linear (delta : BitVec 64) : LinearRegisterStep (.adr false .x1 delta) := by
  intro s
  rfl

private theorem prepare_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents prepare s = decodedEvents prepare t := by
  let alloc := Instr.addSubImm .W64 .SUB .sp .sp 192 false
  have effect (u : State) : execInstWithSvc noSyscalls alloc u = (u.writeReg64 .sp (u.sp - 192)).advancePC := by
    simp [alloc, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64]
    rw [show (18446744073709551423#64 : BitVec 64) = ~~~192#64 from rfl, addWithCarry64_sub]
  let rest := prepare.drop 1
  have form : prepare = alloc :: rest := rfl
  rw [form, decodedEvents, decodedEvents]
  congr 1
  · change observation s.pc (execInstWithSvc noSyscalls alloc s).pc s.sp
        (execInstWithSvc noSyscalls alloc s).sp = observation t.pc (execInstWithSvc noSyscalls alloc t).pc
        t.sp (execInstWithSvc noSyscalls alloc t).sp
    simp only [effect, State.advancePC, State.writeReg64, pc, sp]
  · apply linear_events
    · intro op member
      change op ∈ [mov .x19 .x0, mov .x21 .x1, mov .x20 .x2, address .x22 .x2 160,
        mov .x23 .x3, mov .x24 .x4, address .x0 .sp 0, .adr false .x1 (-0x294),
        .moveWide .W64 .MOVZ .x2 27 0] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact move_linear _ _
      · exact move_linear _ _
      · exact move_linear _ _
      · exact address_linear _ _ _
      · exact move_linear _ _
      · exact move_linear _ _
      · exact address_linear _ _ _
      · exact adr_linear _
      · exact imm_linear _ _
    · simp only [effect, State.advancePC, State.writeReg64, pc]
    · simp only [effect, State.advancePC, State.writeReg64, sp]

private theorem trace_decoded (ops : List Instr) (s : State) : decodedEvents ops s = trace ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [decodedEvents, trace, ih]

theorem entry_public {layout : LinkLayout} {s t : State} (a : CallerEntry layout s) (b : CallerEntry layout t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) : decodedEvents entryCode s = decodedEvents entryCode t := by
  have shape (u : State) (entry : CallerEntry layout u) :
      decodedEvents entryCode u = saveTrace u.pc u.sp 96 ++ decodedEvents prepare (enteredState u 96) := by
    have observed := observed_save u 96 entry.saveAccess.aligned entry.saveAccess.frameAligned entry.saveAccess.saved
    have stepped := enter_code u 96 entry.saveAccess.aligned entry.saveAccess.frameAligned entry.saveAccess.saved
    rw [entryCode, decodedEvents_append, trace_decoded (saveCode 96), observed, stepped]
  have prep := prepare_public (s := enteredState s 96) (t := enteredState t 96)
    (congrArg (· + 28#64) pc) (congrArg (· - 96#64) sp)
  rw [shape s a, shape t b, prep, pc, sp]

theorem branch_link_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) (delta : BitVec 64) :
    instructionObservation (.bl delta) s = instructionObservation (.bl delta) t := by
  change observation s.pc (s.pc + delta) s.sp s.sp = observation t.pc (t.pc + delta) t.sp t.sp
  rw [pc, sp]

end Discv5.IDVerify.ARM64
