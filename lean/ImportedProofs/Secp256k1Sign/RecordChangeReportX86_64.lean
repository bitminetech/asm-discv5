import ImportedProofs.Secp256k1Sign.RecordChangeSchedule
import ImportedProofs.Secp256k1Sign.RecordChangePublicX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordBuild.X86_64 (parent_append)

open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 45000
set_option maxHeartbeats 3800000
attribute [local irreducible] RecordBuild.reference

def reads (a : Addresses) (s : Cpu) : Block → Prop
  | .enter => s.regs.rdi = a.scratch
  | .select | .entry => s.regs.rbx = a.event
  | .increment | .decrement => s.regs.rbp = a.state
  | _ => True

structure Positioned (a : Addresses) (s : Cpu) (b : Block) : Prop where
  pc : s.rip = a.pc + BitVec.ofNat 64 (offset b)
  stack : s.regs.rsp = if b = .enter then a.sp else a.sp - 56
  access : s.ms = none
  inputs : reads a s b

variable {a : Addresses} {x : Input} {req : Request} {sk other : Vector UInt8 32}

def observedBlock (s : Cpu) (b : Block) :=
  parentTrace (block b) s

theorem Positioned.agree {s t : Cpu} {b : Block} (left : Positioned a s b)
    (right : Positioned a t b) :
    observedBlock s b = observedBlock t b := by
  apply block_public b left.access right.access (left.pc.trans right.pc.symm) (left.stack.trans right.stack.symm)
  have one := left.inputs
  have two := right.inputs
  cases b <;> simp only [SameInputs,reads] at one two ⊢ <;> try trivial
  all_goals exact one.trans two.symm

def observations (states : Block → Cpu) (bs : List Block) :=
  bs.map fun b => observedBlock (states b) b

theorem observations_public (left right : Block → Cpu) (release : Release x req sk other)
    (one : ∀ b ∈ path req.endpoint (route x req sk), Positioned a (left b) b)
    (two : ∀ b ∈ path req.endpoint (route x req other), Positioned a (right b) b) :
    observations left (path req.endpoint (route x req sk)) =
    observations right (path req.endpoint (route x req other)) := by
  rw [← release.route_eq] at two ⊢
  exact List.map_congr_left fun b hb => (one b hb).agree (two b hb)

def limits (build : Nat) : Limits := ⟨1548,6500,13200,build,701⟩

theorem steps_bound (e : Bool) (r : Result) (cost : Call → Nat) (build : Nat)
    (calls : ∀ c ∈ (path e r).filterMap Block.edge, cost c ≤ (limits build).budget c) :
    localSteps e r + nestedSteps cost (path e r) ≤ 16339 + build := by
  have nested := nested_bound _ _ _ _ calls
  have localCount := path_bound e r
  simp [Limits.bound,limits] at nested
  omega

end Discv5.RecordChange.X86_64
