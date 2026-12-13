import ImportedProofs.Secp256k1LiftX.ARM64.LocalReplay
import Proofs.P256ModPow.ARMEqual
import Proofs.ModularAdd.ARMEqual
import Proofs.ModularSub.ARMEqual

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)

inductive Routine where
  | lift
  | arithmetic (child : Child)

def childAddress (base : Word) (child : Child) : Word :=
  base + BitVec.ofNat 64 child.offset

def powAddress (base : Word) := childAddress base .pow

def images (base : Word) : Routine → Arm64.Program
  | .lift => image base
  | .arithmetic .pow => Crypto.P256.ModPow.ARM64.imageAt (powAddress base) .exponentiate
  | .arithmetic .mul => Crypto.P256.ModPow.ARM64.imageAt (powAddress base) .multiply
  | .arithmetic .add => Crypto.P256.ModAdd.ARM64.program (childAddress base .add)
  | .arithmetic .sub => Crypto.P256.ModSub.ARM64.program (childAddress base .sub)

theorem mul_address (base : Word) :
    Crypto.P256.ModPow.ARM64.multiplyBase (powAddress base) = childAddress base .mul := by
  unfold Crypto.P256.ModPow.ARM64.multiplyBase powAddress childAddress
  rw [BitVec.add_assoc]
  rfl

private def powerRoutine : Crypto.P256.ModPow.ARM64.Image → Routine
  | .exponentiate => .arithmetic .pow
  | .multiply => .arithmetic .mul

theorem power_replay {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (run : LinkedExecution (Crypto.P256.ModPow.ARM64.imageAt (powAddress base)) s events t) :
    LinkedExecution (images base) s events t := by
  induction run with
  | nil state live => exact .nil state live
  | @step _ _ _ routine _ allowed live opcode fetched rest ih =>
    exact .step (routine := powerRoutine routine) allowed live
      (by cases routine <;> exact opcode) (by cases routine <;> exact fetched) ih

structure Jumped (before after : Arm64.State) (target : Word) : Prop where
  pc : after.pc = target
  link : after.readReg64 .lr = before.pc + 4#64
  stack : after.sp = before.sp
  memory : after.mem = before.mem
  live : after.status = before.status

theorem Call.jump (call : Call) (base : Word) (s : Arm64.State)
    (pc : s.pc = base + BitVec.ofNat 64 call.offset) :
    Jumped s (execute call.op s) (childAddress base call.child) := by
  cases call <;> rw [Call.op, call_state] <;>
    refine ⟨?_, rfl, rfl, rfl, rfl⟩ <;>
    change s.pc + _ = _ <;>
    rw [pc, BitVec.add_assoc] <;> rfl

theorem Call.linked (call : Call) {base : Word} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 call.offset)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (images base) s [instructionObservation call.op s] (execute call.op s) :=
  call.replay (images base) .lift rfl pc loaded live

end Discv5.Imported.Secp256k1LiftX.ARM64
