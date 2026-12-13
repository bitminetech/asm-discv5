import ImportedProofs.Secp256k1LiftX.ARM64.ScheduledReturn
import Proofs.P256ModPow.ARMSystemFrame

namespace Discv5.Imported.Secp256k1LiftX.ARM64

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

open Arm64 (Instr State)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModPow.ARM64 (SystemFrame keepPlatformRegister)

private def ordinaryTransfer (op : Instr) : Bool :=
  match op with
  | .bl _ | .tbz .. => true
  | _ => false

private def fixedShift : Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x22

private def preservesPlatform (op : Instr) : Bool :=
  preservesRegisters keepPlatformRegister op || (ordinaryTransfer op || decide (op = fixedShift))

private theorem keeps_platform_direct {s t : State}
    (r : t.readReg64 .x18 = s.readReg64 .x18) (v : t.vregs = s.vregs)
    (f : t.fpsr = s.fpsr) (tp : t.tpidrEl0 = s.tpidrEl0) : SystemFrame s t := by
  refine ⟨?_, v, f, tp⟩
  intro i kept
  have eq : i = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp kept)
  subst i
  exact r

private theorem shift_frame (s : State) :
    SystemFrame s (execute (.dataProc2 .W64 .LSRV .x10 .x10 .x22) s) := by
  apply keeps_platform_direct <;> rfl

private theorem branch_frame (s : State) (op : Instr) (safe : ordinaryTransfer op = true) :
    SystemFrame s (execute op s) := by
  unfold ordinaryTransfer at safe
  split at safe
  · apply keeps_platform_direct <;> rfl
  · rw [Crypto.ARM64.Linked.test_bit_step]
    split <;> apply keeps_platform_direct <;> rfl
  · contradiction

private theorem platform_instruction (s : State) (op : Instr)
    (safe : preservesPlatform op = true) : SystemFrame s (execute op s) := by
  simp only [preservesPlatform, Bool.or_eq_true, decide_eq_true_eq] at safe
  rcases safe with regular | branch | shift
  · exact instruction_register_frame _ _ _ regular
  · exact branch_frame s op branch
  · subst op
    exact shift_frame s

private def checkPlatform (prog : Arm64.Program) : Bool :=
  (List.range (prog.code.length / 4)).all fun i =>
    (((prog.readWordOff (4 * i)).bind Arm64.decode).map preservesPlatform).getD false

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
private theorem platform_image (base : Word) (routine : Routine) :
    checkPlatform (images base routine) = true := by
  cases routine with
  | lift =>
    change checkPlatform (images 0#64 .lift) = true
    decide +kernel
  | arithmetic child =>
    cases child with
    | mul =>
      change checkPlatform (images 0#64 (.arithmetic .mul)) = true
      decide +kernel
    | pow =>
      change checkPlatform (images 0#64 (.arithmetic .pow)) = true
      decide +kernel
    | add =>
      change checkPlatform (images 0#64 (.arithmetic .add)) = true
      decide +kernel
    | sub =>
      change checkPlatform (images 0#64 (.arithmetic .sub)) = true
      decide +kernel

private theorem checked_fetch {prog : Arm64.Program} {pc : Word} {op : Instr}
    (check : checkPlatform prog = true) (fetched : prog.fetch pc = some op) :
    preservesPlatform op = true := by
  let off := (pc - prog.base).toNat
  unfold Arm64.Program.fetch at fetched
  split at fetched
  · contradiction
  change (prog.readWordOff off).bind Arm64.decode = some op at fetched
  have aligned : off % 4 = 0 := by
    by_contra h
    simp [Arm64.Program.readWordOff, h] at fetched
  have bound : off + 4 ≤ prog.code.length := by
    have read : (prog.readWordOff off).isSome = true := by
      cases result : prog.readWordOff off
      · simp [result] at fetched
      · rfl
    unfold Arm64.Program.readWordOff at read
    rw [if_neg (fun unequal => unequal aligned)] at read
    cases tail : prog.code.drop off with
    | nil => simp [tail] at read
    | cons a rem =>
      cases rem with
      | nil => simp [tail] at read
      | cons b rem =>
        cases rem with
        | nil => simp [tail] at read
        | cons c rem =>
          cases rem with
          | nil => simp [tail] at read
          | cons d rem =>
            have count := congrArg List.length tail
            simp only [List.length_drop, List.length_cons] at count
            omega
  have index : off / 4 < prog.code.length / 4 := by omega
  have checked := List.all_eq_true.mp check (off / 4) (List.mem_range.mpr index)
  have address : 4 * (off / 4) = off := by omega
  rw [address, fetched] at checked
  exact checked

theorem serial_platform {base : Word} {before out : State} {events : List InstructionObservation}
    (run : LinkedExecution (images base) before events out) : SystemFrame before out := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step before _ op routine _ _ _ site _ _ rest =>
    exact (platform_instruction before op (checked_fetch (platform_image base routine) site)).trans rest

theorem scheduled_platform {base : Word} {before out : State} {events : List InstructionObservation}
    {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat}
    (run : LinkedSchedule (images base) env tick before events out) : SystemFrame before out := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step i state _ op routine _ _ _ site _ _ _ _ later =>
    have cpu := env.cpu i state
    have regs : (env.advance i state).readReg64 .x18 = state.readReg64 .x18 := by
      simpa only [projection_read64] using congrArg (fun s : State => s.readReg64 .x18) cpu
    have vectors := congrArg State.vregs cpu
    have fpsr := congrArg State.fpsr cpu
    have tls := congrArg State.tpidrEl0 cpu
    have peer : SystemFrame state (env.advance i state) :=
      keeps_platform_direct regs vectors fpsr tls
    have instruction := platform_instruction (env.advance i state) op (checked_fetch (platform_image base routine) site)
    exact peer.trans (instruction.trans later)

theorem schedule_cpu_abi {base : Word} {before out : State} {events : List InstructionObservation}
    {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat}
    (run : LinkedSchedule (images base) env tick before events out)
    (stack : out.sp = before.sp)
    (saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = before.readReg64 (savedRegister i.val)) :
    ModeledCPUABI before out := by
  have platform := scheduled_platform run
  refine ⟨?_, stack, platform.vectors, platform.fpsr, platform.threadPointer⟩
  funext i
  unfold nonvolatile
  fin_cases i
  · exact platform.regs 18 (by decide)
  · exact saved 2
  · exact saved 3
  · exact saved 4
  · exact saved 5
  · exact saved 6
  · exact saved 7
  · exact saved 8
  · exact saved 9
  · exact saved 10
  · exact saved 11
  · exact saved 0
  · exact saved 1

theorem first_return_abi {s : State} (entry : LiftEntry s)
    (continuation : ∀ routine, (images s.pc routine).fetch (s.readReg64 .lr) = none)
    (environment : BorrowEnvironment (wrapperScope s) (fun _ => True)) (tick : Nat) :
    ∃ events out, LinkedSchedule (images s.pc) environment tick s events out ∧
      events.length ≤ 120000 ∧
      (∀ e ∈ events, CallAccess (wrapperScope s) (observedAccessEvent e)) ∧
      (∀ e ∈ events, e.pc ≠ s.readReg64 .lr) ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ ModeledCPUABI s out ∧
      (∀ addr, (wrapperScope s).protected addr → ¬(wrapperScope s).exclusive addr →
        out.mem.cells addr = s.mem.cells addr) ∧
      match liftX (originalTag s).toNat (originalX s) with
      | none => out.readReg64 .x0 = 5#64 ∧ rejectionMemory s out
      | some point => out.readReg64 .x0 = 0#64 ∧ returnedPoint s out = montgomeryPoint point := by
  obtain ⟨events, out, run, cost, access, first, pc, sp, live, saved, frame, value⟩ :=
    scheduled_first_return entry continuation environment tick
  exact ⟨events, out, run, cost, access, first, pc, live, schedule_cpu_abi run sp saved, frame, value⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
