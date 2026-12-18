import ImportedProofs.Secp256k1ECDH.ARM64.FirstReturn
import Models.ARM64CallFrame
import Proofs.P256ModPow.ARMSystemFrame

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Linked (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule test_bit_step)
open Crypto.ARM64.CallFrame (ordinaryScalar)
open Crypto.Baseline (BorrowScope DataRace)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModPow.ARM64 (SystemFrame keepPlatformRegister)

private def transfer (op : Instr) : Bool :=
  match op with
  | .bl _ | .tbz .. => true
  | _ => false

private def pointShift : Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x21
private def powerShift : Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x22

private def platformSafe (op : Instr) : Bool :=
  preservesRegisters keepPlatformRegister op || transfer op ||
    decide (op = pointShift) || decide (op = powerShift)

private theorem direct_frame {s t : State}
    (reg : t.readReg64 .x18 = s.readReg64 .x18)
    (vectors : t.vregs = s.vregs) (fpsr : t.fpsr = s.fpsr) (tls : t.tpidrEl0 = s.tpidrEl0) :
    SystemFrame s t := by
  refine ⟨?_, vectors, fpsr, tls⟩
  intro i reserved
  have eq : i = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp reserved)
  subst i
  exact reg

private theorem instruction_frame (s : State) (op : Instr)
    (safe : platformSafe op = true) : SystemFrame s (execute op s) := by
  simp only [platformSafe, Bool.or_eq_true, decide_eq_true_eq] at safe
  rcases safe with ((ordinary | branch) | point) | power
  · exact instruction_register_frame _ _ _ ordinary
  · unfold transfer at branch
    split at branch
    · apply direct_frame <;> rfl
    · rw [test_bit_step]
      split <;> apply direct_frame <;> rfl
    · contradiction
  · subst op
    apply direct_frame <;> rfl
  · subst op
    apply direct_frame <;> rfl

def scalarForm (op : Instr) : Bool :=
  ordinaryScalar op || match op with
  | .bl .. | .tbz .. | .addSubCarry .. | .dataProc3 .. | .condSelect ..
  | .dataProc2 .W64 .LSRV .. => true
  | _ => false

private def checkedForm (op : Instr) := platformSafe op && scalarForm op

private def decodeWord : List (BitVec 8) → Option Instr
  | a :: b :: c :: d :: _ => Arm64.decode (d ++ c ++ b ++ a)
  | _ => none

private def platformCode : List (BitVec 8) → Bool
  | a :: b :: c :: d :: rest => (decodeWord (a :: b :: c :: d :: rest)).all checkedForm &&
    platformCode rest
  | _ => true

private def checkPlatform (p : Arm64.Program) : Bool := platformCode p.code

private theorem platform_code_drop (bytes : List (BitVec 8)) (n : Nat)
    (checked : platformCode bytes = true) :
    (decodeWord (bytes.drop (4 * n))).all checkedForm = true := by
  induction n generalizing bytes with
  | zero =>
    match bytes with
    | a :: b :: c :: d :: rest => exact (Bool.and_eq_true_iff.mp checked).1
    | [] | [_] | [_, _] | [_, _, _] => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (4 * n) 4, ← List.drop_drop]
    apply ih
    match bytes with
    | a :: b :: c :: d :: rest => exact (Bool.and_eq_true_iff.mp checked).2
    | [] | [_] | [_, _] | [_, _, _] => rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in

private theorem codeAtZero (base : Word) (routine : Image) :
    (images base routine).code = (images 0#64 routine).code := by
  cases routine with
  | wrapper => rfl
  | lift r =>
    cases r with
    | lift => rfl
    | arithmetic r => cases r <;> rfl
  | mul i =>
    cases i with
    | wrapper => rfl
    | add i => cases i with | wrapper => rfl | child o => cases o <;> rfl
    | double i => cases i with | wrapper => rfl | child o => cases o <;> rfl
  | affine r => cases r <;> rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem platform_image (base : Word) (routine : Image) :
    checkPlatform (images base routine) = true := by
  unfold checkPlatform
  rw [codeAtZero]
  cases routine with
  | wrapper => decide +kernel
  | lift child =>
    cases child with
    | lift => decide +kernel
    | arithmetic child => cases child <;> decide +kernel
  | mul i =>
    cases i with
    | wrapper => decide +kernel
    | add i => cases i with | wrapper => decide +kernel | child o => cases o <;> decide +kernel
    | double i => cases i with | wrapper => decide +kernel | child o => cases o <;> decide +kernel
  | affine child => cases child <;> decide +kernel

private theorem checked_fetch {p : Arm64.Program} {pc : Word} {op : Instr}
    (check : checkPlatform p = true) (fetched : p.fetch pc = some op) :
    checkedForm op = true := by
  unfold Arm64.Program.fetch at fetched
  split at fetched
  · contradiction
  let off := (pc - p.base).toNat
  let bytes := p.code
  change ((if off % 4 ≠ 0 then none else match bytes.drop off with
    | a :: b :: c :: d :: _ => some (d ++ c ++ b ++ a)
    | _ => none).bind Arm64.decode) = some op at fetched
  have aligned : off % 4 = 0 := by
    by_contra h
    simp only [if_pos h, Option.bind_none, reduceCtorEq] at fetched
  rw [if_neg (not_not_intro aligned)] at fetched
  have decoded : decodeWord (bytes.drop off) = some op := by
    revert fetched
    cases bytes.drop off with
    | nil => simp [decodeWord]
    | cons a rest =>
      cases rest with
      | nil => simp [decodeWord]
      | cons b rest =>
        cases rest with
        | nil => simp [decodeWord]
        | cons c rest => cases rest <;> simp [decodeWord]
  have safe := platform_code_drop bytes (off / 4) check
  rw [show 4 * (off / 4) = off by omega, decoded] at safe
  exact safe

theorem fetched_platform {base : Word} {routine : Image} {pc : Word} {op : Instr}
    (site : (images base routine).fetch pc = some op) (s : State) :
    SystemFrame s (execute op s) :=
  instruction_frame s op (Bool.and_eq_true_iff.mp (checked_fetch (platform_image base routine) site)).1

theorem serial_platform {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (images base) s events t) : SystemFrame s t := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step before _ op routine _ _ _ site _ _ rest =>
    exact (fetched_platform site before).trans rest

/-- Extend the fetched integer schedule with the caller's per-thread FPCR. -/
inductive ScalarSchedule {base : Word} {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Crypto.ARM64.CallFrame.State → List InstructionObservation → Crypto.ARM64.CallFrame.State → Prop where
  | nil (tick : Nat) (s : Crypto.ARM64.CallFrame.State) : ScalarSchedule (base := base) env tick s [] s
  | step {tick : Nat} {s out : Crypto.ARM64.CallFrame.State} {op : Instr} {image : Image}
      {events : List InstructionObservation}
      (scalar : scalarForm op = true)
      (allowed : Crypto.ARM64.Linked.Operation op)
      (running : (env.advance tick s.cpu).status = .Running)
      (site : (images base image).fetch (env.advance tick s.cpu).pc = some op)
      (fetched : (images base image).fetchMem (env.advance tick s.cpu).mem (env.advance tick s.cpu).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s.cpu)) = GlobalTail (env.advance tick s.cpu))
      (safe : ¬ DataRace (observedAccessEvent (instructionObservation op (env.advance tick s.cpu))) (env.event tick s.cpu))
      (tail : ScalarSchedule (base := base) env (tick + 1) ⟨execute op (env.advance tick s.cpu), s.fpcr⟩ events out) :
      ScalarSchedule (base := base) env tick s (instructionObservation op (env.advance tick s.cpu) :: events) out

theorem liftScalarSchedule {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s out : State}
    {events : List InstructionObservation} (run : LinkedSchedule (images base) env tick s events out)
    (fpcr : BitVec 32) :
    ScalarSchedule (base := base) env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil tick cpu => exact .nil tick ⟨cpu, fpcr⟩
  | @step _ _ _ op routine _ allowed running site fetched global safe _ ih =>
    exact .step (Bool.and_eq_true_iff.mp (checked_fetch (platform_image base routine) site)).2
      allowed running site fetched global safe ih

theorem ScalarSchedule.preservesFPCR {base : Word} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s t : Crypto.ARM64.CallFrame.State}
    {events : List InstructionObservation} (run : ScalarSchedule (base := base) env tick s events t) :
    t.fpcr = s.fpcr := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ _ _ ih => exact ih

end Discv5.Imported.Secp256k1ECDH.ARM64
