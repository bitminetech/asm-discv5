import ImportedProofs.Secp256k1Decompress.ARM64.Serial
import Proofs.P256ModPow.ARMSystemFrame

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution test_bit_step)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModPow.ARM64 (SystemFrame keepPlatformRegister)

private def transfer (op : Instr) : Bool :=
  match op with
  | .bl _ | .tbz .. => true
  | _ => false

private def fixedShift : Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x22

private def platformSafe (op : Instr) : Bool :=
  preservesRegisters keepPlatformRegister op || transfer op ||
    decide (op = fixedShift) || decide (op = rejectGate)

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
  rcases safe with ((ordinary | branch) | shift) | reject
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
    rw [reject_step]
    split <;> apply direct_frame <;> rfl

private def decodeWord : List (BitVec 8) → Option Instr
  | a :: b :: c :: d :: _ => Arm64.decode (d ++ c ++ b ++ a)
  | _ => none

private def platformCode : List (BitVec 8) → Bool
  | a :: b :: c :: d :: rest => (decodeWord (a :: b :: c :: d :: rest)).all platformSafe &&
    platformCode rest
  | _ => true

private def checkPlatform (p : Arm64.Program) : Bool := platformCode p.code

private theorem platform_code_drop (bytes : List (BitVec 8)) (n : Nat)
    (checked : platformCode bytes = true) :
    (decodeWord (bytes.drop (4 * n))).all platformSafe = true := by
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

private theorem codeAtZero (base : Word) (routine : Routine) :
    (images base routine).code = (images 0#64 routine).code := by
  cases routine with
  | decompress => rfl
  | lift r =>
    cases r with
    | lift => rfl
    | arithmetic r => cases r <;> rfl
  | affine r => cases r <;> rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem platform_image (base : Word) (routine : Routine) :
    checkPlatform (images base routine) = true := by
  unfold checkPlatform
  rw [codeAtZero]
  cases routine with
  | decompress => decide +kernel
  | lift child =>
    cases child with
    | lift => decide +kernel
    | arithmetic child => cases child <;> decide +kernel
  | affine child => cases child <;> decide +kernel

private theorem checked_fetch {p : Arm64.Program} {pc : Word} {op : Instr}
    (check : checkPlatform p = true) (fetched : p.fetch pc = some op) :
    platformSafe op = true := by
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

theorem serial_platform {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (images base) s events t) : SystemFrame s t := by
  induction run with
  | nil => exact RegisterFrame.refl _ _
  | @step before _ op routine _ _ _ site _ _ rest =>
    exact (instruction_frame before op (checked_fetch (platform_image base routine) site)).trans rest

end Discv5.Imported.Secp256k1Decompress.ARM64
