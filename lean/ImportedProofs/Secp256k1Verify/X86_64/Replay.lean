import ImportedProofs.Secp256k1Verify.X86_64.Code
import ImportedProofs.Secp256k1LiftX.X86_64.WrapperReplay
import ImportedProofs.Secp256k1PointAffine.X86_64.Replay
import ImportedProofs.Secp256k1PointMul.X86_64.Replay

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

private abbrev frameFamily := Crypto.P256.PointLoad.X86_64.family 0
private abbrev liftFamily (base : Val) := Secp256k1LiftX.X86_64.family (base + BitVec.ofNat 64 liftOffset)
private abbrev affineFamily (base : Val) :=
  Secp256k1PointAffine.X86_64.familyAt (base + BitVec.ofNat 64 affineOffset)

private abbrev pointMulFamily (base : Val) :=
  Secp256k1PointMul.X86_64.familyAt (base + BitVec.ofNat 64 pointMulOffset)
private abbrev pointAddFamily (base : Val) :=
  Secp256k1PointAdd.X86_64.familyAt (base + BitVec.ofNat 64 pointAddOffset)

inductive Routine where
  | verify
  | lift (part : Secp256k1LiftX.X86_64.Routine)
  | scalar (part : Secp256k1PointMul.X86_64.Image)
  | add (part : Secp256k1PointAdd.X86_64.Image)
  | affine (part : Secp256k1PointAffine.X86_64.Image)

def family (base : Val) : Family Routine where
  bytes
    | .verify => instructions
    | .lift part => (liftFamily base).bytes part
    | .scalar part => (pointMulFamily base).bytes part
    | .add part => (pointAddFamily base).bytes part
    | .affine part => (affineFamily base).bytes part
  address
    | .verify => base
    | .lift part => (liftFamily base).address part
    | .scalar part => (pointMulFamily base).address part
    | .add part => (pointAddFamily base).address part
    | .affine part => (affineFamily base).address part
  decoder
    | .verify => decodeChunk
    | .lift part => (liftFamily base).decoder part
    | .scalar part => (pointMulFamily base).decoder part
    | .add part => (pointAddFamily base).decoder part
    | .affine part => (affineFamily base).decoder part
  form
    | .verify => frameFamily.form .parent
    | .lift part => (liftFamily base).form part
    | .scalar part => (pointMulFamily base).form part
    | .add part => (pointAddFamily base).form part
    | .affine part => (affineFamily base).form part
  observes
    | .verify => frameFamily.observes .parent
    | .lift part => (liftFamily base).observes part
    | .scalar part => (pointMulFamily base).observes part
    | .add part => (pointAddFamily base).observes part
    | .affine part => (affineFamily base).observes part
  observes_overlay := by
    intro r s m op
    cases r with
    | verify => exact frameFamily.observes_overlay .parent s m op
    | lift part => exact (liftFamily base).observes_overlay part s m op
    | scalar part => exact (pointMulFamily base).observes_overlay part s m op
    | add part => exact (pointAddFamily base).observes_overlay part s m op
    | affine part => exact (affineFamily base).observes_overlay part s m op
  memory_effect := by
    intro r i kind s m data live seen agree
    cases r with
    | verify => exact frameFamily.memory_effect kind s m data live seen agree
    | lift part => exact (liftFamily base).memory_effect (r := part) kind s m data live seen agree
    | scalar part => exact (pointMulFamily base).memory_effect (r := part) kind s m data live seen agree
    | add part => exact (pointAddFamily base).memory_effect (r := part) kind s m data live seen agree
    | affine part => exact (affineFamily base).memory_effect (r := part) kind s m data live seen agree
  platform := by
    intro r i kind s live
    cases r with
    | verify => exact frameFamily.platform kind s live
    | lift part => exact (liftFamily base).platform (r := part) kind s live
    | scalar part => exact (pointMulFamily base).platform (r := part) kind s live
    | add part => exact (pointAddFamily base).platform (r := part) kind s live
    | affine part => exact (affineFamily base).platform (r := part) kind s live

theorem lift_replay {base : Val} {a : Authority} {s t : Cpu} {trace : List Event}
    (run : LinkedReplay (liftFamily base) a s trace t) :
    LinkedReplay (family base) a s trace t := by
  induction run with
  | nil => exact .nil _
  | @step start out part op rest data live found form observed permitted tail ih =>
    exact LinkedReplay.step (family := family base) (r := .lift part) live found form observed permitted ih

theorem affine_replay {base : Val} {a : Authority} {s t : Cpu} {trace : List Event}
    (run : LinkedReplay (affineFamily base) a s trace t) :
    LinkedReplay (family base) a s trace t := by
  induction run with
  | nil => exact .nil _
  | @step start out part op rest data live found form observed permitted tail ih =>
    exact LinkedReplay.step (family := family base) (r := .affine part) live found form observed permitted ih

theorem wrapper_step {base : Val} {a : Authority} {s : Cpu} {op : Instr} {data}
    (live : s.ms = none)
    (found : Crypto.X86_64.FieldReplay.fetch decodeChunk instructions base s = some op)
    (form : (family base).form .verify op)
    (observed : (family base).observes .verify s op = some data)
    (permitted : PermittedAccesses a s op data) :
    LinkedReplay (family base) a s [(s.rip, op, data)] (X86.step op s) :=
  LinkedReplay.step (family := family base) (r := .verify) live found form observed permitted (.nil _)

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants execute_live_before)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Crypto.P256.PointLoad.X86_64 (scalar_access local_observations parentTrace)

def checkPath : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength instructions ∧ off < 2 ^ 64) &&
      (wrapperShape i.op).isSome && (tail.isEmpty || Crypto.X86_64.linear i) && checkPath (off + i.len) tail

theorem path_replay {base : Val} {a : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (checked : checkPath off ops = true) (pc : s.rip = base + BitVec.ofNat 64 off)
    (image : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (grants : DataGrants a ops s) (done : (execute ops s).ms = none) :
    LinkedReplay (family base) a s (parentTrace ops s) (execute ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons op tail ih =>
    simp only [checkPath, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨parsed, size, fit⟩, supported⟩, linear⟩, rest⟩ := checked
    obtain ⟨⟨data, observed, allowed⟩, remaining⟩ := grants
    have form := Crypto.Kzg.FrFromBytes.X86_64.wrapper_form supported
    have permissions : PermittedAccesses a s op data := by
      refine ⟨?_, allowed⟩
      rintro _ ⟨j, inside, rfl⟩
      change j < op.len at inside
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact rights.code _ (by omega)
    have live := execute_live_before (op :: tail) s done
    have found := fetch_loaded image pc fit parsed
    have seen : (family base).observes .verify s op = some data :=
      (local_observations form _).trans ((scalar_access supported).trans observed)
    have head := wrapper_step live found (.parent form) seen permissions
    have eventSeen : Crypto.P256.PointLoad.X86_64.Image.parent.observes s op = some data := seen
    rw [parentTrace, eventSeen, Option.getD_some]
    cases tail with
    | nil => exact head
    | cons i restOps =>
      have nextLive := execute_live_before (i :: restOps) (step op s) done
      have nextPC := form.next_pc live nextLive (by simpa using linear)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPC
      have still := head.keeps_code ⟨rights.code, rights.separate⟩ image
      exact head.append (ih rest nextPC still remaining done)

end Discv5.Imported.Secp256k1Verify.X86_64
