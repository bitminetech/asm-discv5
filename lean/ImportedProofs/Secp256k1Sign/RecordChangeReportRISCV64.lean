import ImportedProofs.Secp256k1Sign.RecordChangeSchedule
import ImportedProofs.Secp256k1Sign.RecordChangePublicRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  NativeEffects SamePermission applyPeer)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 45000
set_option maxHeartbeats 3800000
attribute [local irreducible] RecordBuild.reference

def reads (a : Addresses) (s : CPU) : Block → Prop
  | .enter => s.reg 2 = a.sp ∧ s.reg 10 = a.scratch
  | .select | .entry => s.reg 9 = a.event
  | .increment | .decrement => s.reg 18 = a.state
  | .exit => s.reg 2 = a.sp - 112
  | _ => True

structure Positioned (a : Addresses) (s : CPU) (b : Block) : Prop where
  pc : s.pc = a.pc + BitVec.ofNat 64 (offset b)
  inputs : reads a s b

variable {a : Addresses} {x : Input} {req : Request} {sk other : Vector UInt8 32}

def observedBlock (a : Addresses) (s : CPU) (b : Block) :=
  observation a.pc s b

theorem Positioned.agree {s t : CPU} {b : Block} (left : Positioned a s b)
    (right : Positioned a t b) :
    observedBlock a s b = observedBlock a t b := by
  apply block_public a.pc b (left.pc.trans right.pc.symm)
  have one := left.inputs
  have two := right.inputs
  cases b <;> simp only [SameInputs,reads,part,Segment.SameInputs] at one two ⊢ <;> try trivial
  all_goals first | exact one.trans two.symm | exact ⟨one.1.trans two.1.symm,one.2.trans two.2.symm⟩

def observations (a : Addresses) (states : Block → CPU) (bs : List Block) :=
  bs.map fun b => observedBlock a (states b) b

theorem observations_public (left right : Block → CPU) (release : Release x req sk other)
    (one : ∀ b ∈ path req.endpoint (route x req sk), Positioned a (left b) b)
    (two : ∀ b ∈ path req.endpoint (route x req other), Positioned a (right b) b) :
    observations a left (path req.endpoint (route x req sk)) =
    observations a right (path req.endpoint (route x req other)) := by
  rw [← release.route_eq] at two ⊢
  exact List.map_congr_left fun b hb => (one b hb).agree (two b hb)

def limits (build : Nat) : Limits := ⟨10810,14504,29089,build,3900⟩

theorem steps_bound (e : Bool) (r : Result) (cost : Call → Nat) (build : Nat)
    (calls : ∀ c ∈ (path e r).filterMap Block.edge, cost c ≤ (limits build).budget c) :
    localSteps e r + nestedSteps cost (path e r) ≤ 50771 + build := by
  have nested := nested_bound _ _ _ _ calls
  have localCount := path_bound e r
  simp [Limits.bound,limits] at nested
  omega

end Discv5.RecordChange.RISCV64
