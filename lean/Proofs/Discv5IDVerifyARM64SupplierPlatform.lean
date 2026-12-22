import Proofs.Discv5IDVerifyARM64SupplierLinked
import Models.ARM64CallFrame
import Proofs.P256ModPow.ARMSystemFrame

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule test_bit_step)
open Crypto.ARM64.CallFrame (ordinaryScalar)
open Crypto.Baseline (BorrowScope DataRace)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModPow.ARM64 (SystemFrame keepPlatformRegister)

set_option maxRecDepth 36000
set_option maxHeartbeats 16000000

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

private theorem checked_fetch {p : Arm64.Program} {pc : BitVec 64} {op : Instr}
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


open Crypto.Secp256k1.Verify.ARM64 (leafImage)

private theorem wrapper_check : checkPlatform (images 0 .wrapper) = true := by decide +kernel

private theorem lift_check (i : Crypto.Secp256k1.LiftX.ARM64.Image) :
    checkPlatform (images 0 (.lift i)) = true := by
  cases i with
  | wrapper | power => decide +kernel
  | field op => cases op <;> decide +kernel

private theorem product_check (i : Crypto.Secp256k1.PointMul.ARM64.Image) :
    checkPlatform (images 0 (.product i)) = true := by
  cases i with
  | main => decide +kernel
  | add r => cases r with
    | parent => decide +kernel
    | field op => cases op <;> decide +kernel
  | double r => cases r with
    | parent => decide +kernel
    | field op => cases op <;> decide +kernel

private theorem affine_check (i : Crypto.Secp256k1.PointAffine.ARM64.Image) :
    checkPlatform (images 0 (.inverse i)) = true := by
  cases i with
  | wrapper => decide +kernel
  | leaf r => cases r <;> decide +kernel

open Crypto.Secp256k1 in
set_option linter.unusedSimpArgs false in
private theorem independent (base : BitVec 64) (r : Image) :
    (images base r).code = (images 0 r).code := by
  cases r
  case' lift i =>
    cases i
    case' field op => cases op
  case' product i =>
    cases i
    case' add j =>
      cases j
      case' field op => cases op
    case' double j =>
      cases j
      case' field op => cases op
  case' inverse i =>
    cases i
    case' leaf j => cases j
  all_goals
    simp only [images,Verify.ARM64.program,Verify.ARM64.leafImage,Verify.fieldKind,
      LiftX.ARM64.imageAt,LiftX.ARM64.wrapperImage,ModPow.ARM64.imageAt,ModPow.ARM64.exponentImage,
      PointMul.ARM64.imageAt,PointMul.ARM64.mulImage,PointAdd.ARM64.imageAt,PointDouble.ARM64.imageAt,
      PointAdd.ARM64.codeImage,PointDouble.ARM64.codeImage,PointAdd.ARM64.fieldImage,
      PointDouble.ARM64.fieldImage,PointAffine.ARM64.imageAt,PointAffine.ARM64.wrapperImage,
      Crypto.Ed25519.ScalarMul.ARM64.program,Crypto.Ed25519.ScalarAdd.ARM64.program,
      ModSub.ARM64.program,Crypto.Poly1305.ARM64.routineImage,Crypto.HMACSHA256.ARM64.programAt]

private theorem platform_image (base : BitVec 64) (routine : Image) :
    checkPlatform (images base routine) = true := by
  unfold checkPlatform
  rw [independent]
  cases routine with
  | wrapper => exact wrapper_check
  | lift i => exact lift_check i
  | product i => exact product_check i
  | inverse i => exact affine_check i
  | scalar j =>
    have eq : (images 0 (.scalar j)).code = (images 0 (.lift (.field .mul))).code := rfl
    rw [eq]
    exact lift_check (.field .mul)

theorem serial_platform {base : BitVec 64} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (images base) s events t) : SystemFrame s t := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step before _ op routine _ _ _ site _ _ rest =>
    exact (instruction_frame before op (Bool.and_eq_true_iff.mp (checked_fetch (platform_image base routine) site)).1).trans rest

/-- Extend the fetched integer schedule with the caller's per-thread FPCR. -/
inductive ScalarSchedule {base : BitVec 64} {scope : BorrowScope}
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

theorem liftScalarSchedule {base : BitVec 64} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s out : State}
    {events : List InstructionObservation} (run : LinkedSchedule (images base) env tick s events out)
    (fpcr : BitVec 32) :
    ScalarSchedule (base := base) env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩ := by
  induction run with
  | nil tick cpu => exact .nil tick ⟨cpu, fpcr⟩
  | @step _ _ _ op routine _ allowed running site fetched global safe _ ih =>
    exact .step (Bool.and_eq_true_iff.mp (checked_fetch (platform_image base routine) site)).2
      allowed running site fetched global safe ih

theorem ScalarSchedule.preservesFPCR {base : BitVec 64} {scope : BorrowScope}
    {env : BorrowEnvironment scope (fun _ => True)} {tick : Nat} {s t : Crypto.ARM64.CallFrame.State}
    {events : List InstructionObservation} (run : ScalarSchedule (base := base) env tick s events t) :
    t.fpcr = s.fpcr := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ _ _ ih => exact ih

end Discv5.IDVerify.Supplier.ARM64
