import ImportedProofs.Secp256k1LiftX.X86_64.Call
import Proofs.P256PointLoad.X86Native
import Proofs.P256ModPow.X86LinkedFamily
import Proofs.KzgFrFromBytes.X86Linked

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86 Crypto.Baseline
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch)
open Crypto.X86_64 (Event)

private abbrev fieldImage := Crypto.P256.PointLoad.X86_64.Image
private abbrev fieldFamily := Crypto.P256.PointLoad.X86_64.family
private abbrev powerImage := Crypto.P256.ModPow.X86_64.Image
private abbrev powerFamily := Crypto.P256.ModPow.X86_64.familyAt

inductive Routine where
  | lift | power | multiply | add | subtract
  deriving DecidableEq

def Routine.offset : Routine → Nat
  | .lift => 0
  | .power => 0xde0
  | .multiply => 0xec0
  | .add => 0x1280
  | .subtract => 0x12f0

def Routine.bytes : Routine → List (Array UInt8)
  | .lift => instructions
  | .power => Crypto.P256.ModPow.X86_64.instructions
  | .multiply => Crypto.P256.ModMul.X86_64.instructions
  | .add => Crypto.P256.ModAdd.X86_64.instructions
  | .subtract => Crypto.P256.ModSub.X86_64.instructions

def Routine.decoder : Routine → Array UInt8 → Option Instr
  | .lift => decodeChunk
  | .power => Crypto.P256.ModPow.X86_64.decodeChunk
  | _ => Crypto.Kzg.FrMul.X86_64.decodeChunk

def Routine.address (base : Val) (r : Routine) : Val := base + BitVec.ofNat 64 r.offset

def family (base : Val) : Family Routine where
  bytes := Routine.bytes
  address := Routine.address base
  decoder := Routine.decoder
  form
    | .lift => (fieldFamily 0).form .parent
    | .power => (powerFamily 0).form .power
    | .multiply => (powerFamily 0).form .multiply
    | .add => (fieldFamily 0).form (.field .add)
    | .subtract => (fieldFamily 0).form (.field .sub)
  observes
    | .lift => (fieldFamily 0).observes .parent
    | .power => (powerFamily 0).observes .power
    | .multiply => (powerFamily 0).observes .multiply
    | .add => (fieldFamily 0).observes (.field .add)
    | .subtract => (fieldFamily 0).observes (.field .sub)
  observes_overlay := by
    intro r s m i
    cases r
    · exact (fieldFamily 0).observes_overlay .parent s m i
    · exact (powerFamily 0).observes_overlay .power s m i
    · exact (powerFamily 0).observes_overlay .multiply s m i
    · exact (fieldFamily 0).observes_overlay (.field .add) s m i
    · exact (fieldFamily 0).observes_overlay (.field .sub) s m i
  memory_effect := by
    intro r i form s other data live observed agreement
    cases r
    · exact (fieldFamily 0).memory_effect (r := .parent) form s other data live observed agreement
    · exact (powerFamily 0).memory_effect (r := .power) form s other data live observed agreement
    · exact (powerFamily 0).memory_effect (r := .multiply) form s other data live observed agreement
    · exact (fieldFamily 0).memory_effect (r := .field .add) form s other data live observed agreement
    · exact (fieldFamily 0).memory_effect (r := .field .sub) form s other data live observed agreement
  platform := by
    intro r i form s live
    cases r
    · exact (fieldFamily 0).platform (r := .parent) form s live
    · exact (powerFamily 0).platform (r := .power) form s live
    · exact (powerFamily 0).platform (r := .multiply) form s live
    · exact (fieldFamily 0).platform (r := .field .add) form s live
    · exact (fieldFamily 0).platform (r := .field .sub) form s live

private def acceptsForm (i : Instr) : Bool :=
  match i with
  | ⟨.call (.rel _), 5⟩ => true
  | _ => (Crypto.Kzg.FrFromBytes.X86_64.wrapperShape i.op).isSome

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3500000 in
private theorem all_wrapper_forms : instructions.all (fun chunk => (decodeChunk chunk).any acceptsForm) = true := by
  decide +kernel

theorem wrapper_form (base : Val) {chunk : Array UInt8} {i : Instr}
    (member : chunk ∈ instructions) (decoded : decodeChunk chunk = some i) :
    (family base).form .lift i := by
  have checked := List.all_eq_true.mp all_wrapper_forms chunk member
  simp only [decoded, Option.any_some] at checked
  unfold acceptsForm at checked
  split at checked
  next d => exact .call d
  next => exact .parent (Crypto.Kzg.FrFromBytes.X86_64.wrapper_form checked)

theorem power_uses_multiply (base : Val) :
    (family base).address .power + BitVec.ofNat 64 Crypto.P256.ModPow.X86_64.multiplierOffset =
      (family base).address .multiply := by
  simp only [family, Routine.address, Routine.offset, BitVec.add_assoc]
  rfl

def powerRoutine : Crypto.P256.ModPow.X86_64.Image → Routine
  | .power => .power
  | .multiply => .multiply

theorem lift_power_replay {base : Val} {a : Authority} {s t : Cpu} {events : List Event}
    (proof : LinkedReplay (powerFamily ((family base).address .power)) a s events t) :
    LinkedReplay (family base) a s events t := by
  induction proof with
  | nil => exact .nil _
  | @step before after r i trace data live fetched form observed allowed rest ih =>
    cases r
    · exact LinkedReplay.step (family := family base) (r := Routine.power) live fetched form observed allowed ih
    · have fetched' : fetch ((family base).decoder .multiply) ((family base).bytes .multiply)
          ((family base).address .multiply) before = some i := by
        rw [← power_uses_multiply]
        exact fetched
      exact LinkedReplay.step (family := family base) (r := Routine.multiply) live fetched' form observed allowed ih

end Discv5.Imported.Secp256k1LiftX.X86_64
