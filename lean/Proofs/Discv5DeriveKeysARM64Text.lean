import Proofs.Discv5DeriveKeysARM64Confidential

namespace Discv5.DeriveKeys.ARM64.Text

open Arm64 (State Instr)
open Crypto.ARM64.Linked (Word)
open Crypto.AES128CTR.ARM64 (preservesRegisters instruction_register_frame)
open Crypto.P256.ModPow.ARM64 (SystemFrame keepPlatformRegister)
open Crypto.HMACSHA256.ARM64 (hmacLocal programAt routineAddress entry key finish shaAddress)
open Crypto.HKDFSHA256.ARM64 (extract expand)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

private def checkedForm (op : Instr) :=
  !hmacLocal op || preservesRegisters keepPlatformRegister op || (match op with
    | .bl _ => true
    | _ => false)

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

inductive Body where
  | wrapper | copy | hmac | key | finish | extract | expand | sha
  | ecdh (child : Crypto.Secp256k1.ECDH.ARM64.Image)

def part (layout : LinkLayout) (s : State) : Body → Arm64.Program
  | .wrapper => image layout s.pc
  | .copy => Discv5.Copy.ARM64.program (copyBase s)
  | .hmac => programAt entry (routineAddress (hmacBase layout s) entry)
  | .key => programAt key (routineAddress (hmacBase layout s) key)
  | .finish => programAt finish (routineAddress (hmacBase layout s) finish)
  | .extract => programAt extract (routineAddress (hmacBase layout s) extract)
  | .expand => programAt expand (routineAddress (hmacBase layout s) expand)
  | .sha => Crypto.ARM64.Imported.program (shaAddress (hmacBase layout s))
  | .ecdh child => Crypto.Secp256k1.ECDH.ARM64.imagesAt (ecdhBase layout s) child

open Crypto.Secp256k1 in
set_option maxHeartbeats 16000000 in
private theorem ecdh_safe (base : BitVec 64) (i : Crypto.Secp256k1.ECDH.ARM64.Image) :
    platformCode (Crypto.Secp256k1.ECDH.ARM64.imagesAt base i).code = true := by
  have same : (Crypto.Secp256k1.ECDH.ARM64.imagesAt base i).code =
      (Crypto.Secp256k1.ECDH.ARM64.imagesAt 0 i).code := by
    rcases i with _ | (_ | (_ | _ | _) | _) |
      (_ | (_ | (_ | _ | _)) | (_ | (_ | _ | _))) | (_ | (_ | _))
    all_goals
      simp only [ECDH.ARM64.imagesAt, LiftX.ARM64.imageAt, LiftX.ARM64.wrapperImage,
        PointMul.ARM64.imageAt, PointMul.ARM64.mulImage, PointAdd.ARM64.imageAt,
        PointDouble.ARM64.imageAt, PointAffine.ARM64.imageAt, PointAffine.ARM64.wrapperImage,
        PointAdd.ARM64.fieldImage, PointDouble.ARM64.fieldImage, PointAdd.ARM64.codeImage,
        PointDouble.ARM64.codeImage, ModPow.ARM64.imageAt, ModPow.ARM64.exponentImage,
        ModSub.ARM64.program, Crypto.Ed25519.ScalarMul.ARM64.program, Crypto.Ed25519.ScalarAdd.ARM64.program,
        Crypto.Poly1305.ARM64.routineImage, programAt]
  rw [same]
  cases i with
  | main => decide +kernel
  | lift j => cases j with
    | field f => cases f <;> decide +kernel
    | _ => decide +kernel
  | multiply j => cases j with
    | main => decide +kernel
    | add r => cases r with
      | parent => decide +kernel
      | field f => cases f <;> decide +kernel
    | double r => cases r with
      | parent => decide +kernel
      | field f => cases f <;> decide +kernel
  | affine j => cases j with
    | wrapper => decide +kernel
    | leaf f => cases f <;> decide +kernel

private theorem safe (layout : LinkLayout) (s : State) (b : Body) :
    checkPlatform (part layout s b) = true := by
  unfold checkPlatform
  cases b with
  | ecdh child => exact ecdh_safe _ child
  | wrapper => change platformCode (image layout 0).code = true; cases layout <;> decide +kernel
  | copy => simp only [part, Discv5.Copy.ARM64.program, Arm64.Program.ofWords]; decide +kernel
  | hmac => change platformCode (programAt entry 0).code = true; decide +kernel
  | key => change platformCode (programAt key 0).code = true; decide +kernel
  | finish => change platformCode (programAt finish 0).code = true; decide +kernel
  | extract => change platformCode (programAt extract 0).code = true; decide +kernel
  | expand => change platformCode (programAt expand 0).code = true; decide +kernel
  | sha => simp only [part, Crypto.ARM64.Imported.program, Arm64.Program.ofWords]; decide +kernel

theorem frame {layout : LinkLayout} {s : State} {b : Body} {pc : Word} {op : Instr}
    (fetch : (part layout s b).fetch pc = some op) (allowed : hmacLocal op = true) (t : State) :
    SystemFrame t (execute op t) := by
  have checked := checked_fetch (safe layout s b) fetch
  simp only [checkedForm, allowed, Bool.not_true, Bool.false_or, Bool.or_eq_true] at checked
  rcases checked with ok | call
  · exact instruction_register_frame _ _ _ ok
  · split at call
    · refine ⟨?_, rfl, rfl, rfl⟩
      intro i keep
      have eq : i = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp keep)
      subst i
      rfl
    · contradiction

end Discv5.DeriveKeys.ARM64.Text
