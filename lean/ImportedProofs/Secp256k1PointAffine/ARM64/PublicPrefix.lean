import ImportedProofs.Secp256k1PointAffine.ARM64.PublicProduct

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode enteredState
  enter_code save_code_events)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModPow.ARM64 (fixedRegisters PublicFlow operations checkedFlow paired_flow
  entryRegisters exponentInput)

structure WrapperPublic (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  out : s.readReg64 .x0 = t.readReg64 .x0
  input : s.readReg64 .x1 = t.readReg64 .x1
  link : s.readReg64 .lr = t.readReg64 .lr

private def allocateLocal : Arm64.Instr := .addSubImm .W64 .SUB .sp .sp 64 false
private def setupFlow : PublicFlow :=
  fixedRegisters [] ((setup.drop 1).take 3) ++ fixedRegisters [13#5] ((setup.drop 4).take 4) ++
    fixedRegisters [] (setup.drop 8)

private theorem setup_ops : setup = [allocateLocal] ++ operations setupFlow := rfl
private theorem setup_checked : checkedFlow [] setupFlow = true := by decide +kernel

theorem entry_public {s t : Arm64.State} (same : WrapperPublic s t)
    (hs : WrapperEntry s) (ht : WrapperEntry t) :
    decodedEvents entry s = decodedEvents entry t := by
  have gs := hs.entryGrants
  have gt := ht.entryGrants
  have saveS := enter_code _ _ gs.aligned gs.frameAligned gs.saved
  have saveT := enter_code _ _ gt.aligned gt.frameAligned gt.saved
  have frameS := save_code_events _ _ gs.aligned gs.frameAligned gs.saved
  have frameT := save_code_events _ _ gt.aligned gt.frameAligned gt.saved
  have pc : (enteredState s 96#64).pc = (enteredState t 96#64).pc :=
    congrArg (fun a => a + 28#64) same.pc
  have sp : (enteredState s 96#64).sp = (enteredState t 96#64).sp :=
    congrArg (fun a => a - 96#64) same.sp
  have alloc := sp_immediate_observation_eq .SUB 64 false
    (enteredState s 96#64) (enteredState t 96#64) pc sp
  have entries : PublicRegisters [] (execute allocateLocal (enteredState s 96#64))
      (execute allocateLocal (enteredState t 96#64)) :=
    ⟨congrArg InstructionObservation.nextPC alloc, congrArg InstructionObservation.nextSP alloc,
      fun _ hit => (List.not_mem_nil hit).elim⟩
  have ready (u : Arm64.State) (h : WrapperEntry u) :
      (runDecoded (operations setupFlow) (execute allocateLocal (enteredState u 96#64))).status = .Running := by
    rw [← enter_code _ _ h.entryGrants.aligned h.entryGrants.frameAligned h.entryGrants.saved]
    change (runDecoded (operations setupFlow)
      (runDecoded [allocateLocal] (runDecoded (saveCode 96#64) u))).status = .Running
    rw [← run_append, ← setup_ops, ← run_append]
    exact (entry_effect u h.entryGrants).status.trans h.live
  have tail := (paired_flow setupFlow entries (fun absurd => by cases absurd) setup_checked
    (ready s hs) (ready t ht)).1
  change decodedEvents (operations setupFlow) (runDecoded [allocateLocal] (enteredState s 96#64)) =
    decodedEvents (operations setupFlow) (runDecoded [allocateLocal] (enteredState t 96#64)) at tail
  rw [show entry = saveCode 96#64 ++ setup from rfl, decodedEvents_append, decodedEvents_append,
    saveS, saveT, frameS, frameT, same.pc, same.sp, setup_ops,
    decodedEvents_append, decodedEvents_append]
  change _ ++ ([instructionObservation allocateLocal (enteredState s 96#64)] ++ _) =
    _ ++ ([instructionObservation allocateLocal (enteredState t 96#64)] ++ _)
  rw [show instructionObservation allocateLocal (enteredState s 96#64) =
    instructionObservation allocateLocal (enteredState t 96#64) from alloc, tail]

private theorem power_trace_public {b c : Word} (bases : b = c)
    {a : PowerInvocation b} {d : PowerInvocation c}
    (regs : PublicRegisters entryRegisters a.cpu d.cpu)
    (link : a.cpu.readReg64 .lr = d.cpu.readReg64 .lr)
    (exponent : exponentInput a.cpu = exponentInput d.cpu) : a.trace = d.trace := by
  subst c
  exact Crypto.P256.ModPow.ARM64.Invocation.public_trace ⟨regs, link, exponent⟩

attribute [local irreducible] powerEntry entryState

theorem WrapperPublic.power_events {s t : Arm64.State} (same : WrapperPublic s t)
    (hs : WrapperEntry s) (ht : WrapperEntry t) : prefixEvents hs.prefix = prefixEvents ht.prefix := by
  have front := entry_public same hs ht
  have localStackEq : localStack s = localStack t := congrArg (fun w => w - 160#64) same.sp
  have gs := hs.entryGrants
  have gt := ht.entryGrants
  have ls := entry_effect s gs
  have lt := entry_effect t gt
  have branchPC : (entryState s).pc = (entryState t).pc := by rw [ls.pc, lt.pc, same.pc]
  have branchSP := ls.stack.trans (localStackEq.trans lt.stack.symm)
  have jump : instructionObservation exponentiateCall (entryState s) =
      instructionObservation exponentiateCall (entryState t) := call_observation_public _ branchPC branchSP
  have rs := hs.prefix.invocation_registers
  have rt := ht.prefix.invocation_registers
  have childPC : hs.prefix.power.cpu.pc = ht.prefix.power.cpu.pc := by
    rw [hs.prefix.admitted, ht.prefix.admitted]
    change (powerEntry s).pc = (powerEntry t).pc
    rw [power_target s gs, power_target t gt, same.pc]
  have regs : PublicRegisters entryRegisters hs.prefix.power.cpu ht.prefix.power.cpu := by
    refine ⟨childPC, rs.stack.trans (localStackEq.trans rt.stack.symm), ?_⟩
    intro r used
    simp only [entryRegisters, List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with eq | eq | eq | eq <;> subst r
    · exact rs.result.trans (localStackEq.trans rt.result.symm)
    · exact rs.pointZ.trans ((congrArg (fun w => w + 64#64) same.input).trans rt.pointZ.symm)
    · exact rs.exponent.trans ((congrArg (fun w => w + BitVec.ofNat 64 exponentOffset) same.pc).trans rt.exponent.symm)
    · exact rs.modulus.trans ((congrArg (fun w => w + BitVec.ofNat 64 modulusOffset) same.pc).trans rt.modulus.symm)
  have link : hs.prefix.power.cpu.readReg64 .lr = ht.prefix.power.cpu.readReg64 .lr := by
    rw [hs.prefix.admitted, ht.prefix.admitted]
    change (powerEntry s).readReg64 .lr = (powerEntry t).readReg64 .lr
    rw [power_link s gs, power_link t gt, same.pc]
  have exponent (u : Arm64.State) (h : WrapperEntry u) : exponentInput h.prefix.power.cpu = inverseExponent := by
    rw [h.prefix.admitted]
    change exponentInput (powerEntry u) = inverseExponent
    exact h.powerValues.exponent
  have child := power_trace_public same.pc regs link ((exponent s hs).trans (exponent t ht).symm)
  unfold prefixEvents
  rw [front, jump, child]

theorem PrefixReplay.public_pc {s : Arm64.State} (h : WrapperEntry s) (first : PrefixReplay h.prefix) :
    first.out.pc = s.pc + 80#64 := by
  have same : first.out.pc = h.prefix.power.returned.pc :=
    (congrArg Arm64.State.pc first.outcome.cpu).symm
  have link : h.prefix.power.cpu.readReg64 .lr = (powerEntry s).readReg64 .lr := by
    rw [h.prefix.admitted]
    rfl
  exact same.trans (h.prefix.power.returned_pc.trans (link.trans (power_link s h.entryGrants)))

theorem WrapperPublic.suffix_state {s t : Arm64.State} (same : WrapperPublic s t)
    (hs : WrapperEntry s) (ht : WrapperEntry t) (a : PrefixReplay hs.prefix) (b : PrefixReplay ht.prefix) :
    SuffixPublic a.out b.out := by
  have left := a.registers
  have right := b.registers
  refine ⟨?_, ?_, left.xy.trans (same.out.trans right.xy.symm),
    left.point.trans (same.input.trans right.point.symm), ?_⟩
  · rw [a.public_pc hs, b.public_pc ht, same.pc]
  · rw [left.stack, right.stack, localStack, localStack, same.sp]
  · rw [left.table, right.table, same.pc]

end Discv5.Imported.Secp256k1PointAffine.ARM64
