import ImportedProofs.Secp256k1Sign.RecordChangeSchedule
import ImportedProofs.Secp256k1Sign.RecordChangePublicARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Baseline (Address)

open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 45000
set_option maxHeartbeats 3800000
attribute [local irreducible] RecordBuild.reference

def reads (a : Addresses) (x : Input) (req : Request) (sk : Vector UInt8 32) (s : State) : Block → Prop
  | .enter => s.readReg64 .x0 = a.scratch
  | .select => s.readReg64 .x19 = a.event ∧ kind s = if req.endpoint then 4 else 5
  | .entry => s.readReg64 .x19 = a.event
  | .check => s.readReg64 .x0 = if full x req.writes then 1 else 0
  | .status => s.readReg64 .x0 = BitVec.ofNat 64 (RecordBuild.reference (RecordBuild.Change.next x req.writes) sk).1
  | .increment | .decrement => s.readReg64 .x20 = a.state
  | .exit => s.mem.read64 (s.sp + 8) = a.back
  | _ => True

structure Positioned (a : Addresses) (x : Input) (req : Request) (sk : Vector UInt8 32) (s : State) (b : Block) : Prop where
  pc : s.pc = a.pc + BitVec.ofNat 64 (offset b)
  stack : s.sp = if b = .enter then a.sp else a.sp - 96
  access : BlockAccess s b
  inputs : reads a x req sk s b

variable {a : Addresses} {x : Input} {req : Request} {sk other : Vector UInt8 32}

def observedBlock (s : State) (b : Block) :=
  decodedEvents (block b) s

theorem Positioned.agree {s t : State} {b : Block} (left : Positioned a x req sk s b)
    (right : Positioned a x req other t b) (release : Release x req sk other)
    (step : b ∈ path req.endpoint (route x req sk)) :
    observedBlock s b = observedBlock t b := by
  apply block_public b a.pc left.pc (right.pc.trans left.pc.symm) (left.stack.trans right.stack.symm)
    left.access right.access
  have one := left.inputs
  have two := right.inputs
  cases b <;> simp only [SameInputs,reads] at one two ⊢ <;> try trivial
  case status => exact one.trans ((congrArg (BitVec.ofNat 64) (release.status step)).trans two.symm)
  all_goals first | exact one.trans two.symm | exact ⟨one.1.trans two.1.symm,one.2.trans two.2.symm⟩

def observations (states : Block → State) (bs : List Block) :=
  bs.map fun b => observedBlock (states b) b

theorem observations_public (left right : Block → State) (release : Release x req sk other)
    (one : ∀ b ∈ path req.endpoint (route x req sk), Positioned a x req sk (left b) b)
    (two : ∀ b ∈ path req.endpoint (route x req other), Positioned a x req other (right b) b) :
    observations left (path req.endpoint (route x req sk)) =
    observations right (path req.endpoint (route x req other)) := by
  rw [← release.route_eq] at two ⊢
  exact List.map_congr_left fun b hb => (one b hb).agree (two b hb) release hb

def limits (build : Nat) : Limits := ⟨1162,6500,13200,build,2882⟩

theorem steps_bound (e : Bool) (r : Result) (cost : Call → Nat) (build : Nat)
    (calls : ∀ c ∈ (path e r).filterMap Block.edge, cost c ≤ (limits build).budget c) :
    localSteps e r + nestedSteps cost (path e r) ≤ 17290 + build := by
  have nested := nested_bound _ _ _ _ calls
  have localCount := path_bound e r
  simp [Limits.bound,limits] at nested
  omega

end Discv5.RecordChange.ARM64
