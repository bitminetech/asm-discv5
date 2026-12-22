import ImportedProofs.Secp256k1Sign.StepFirstRoundRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}


open Discv5.LogDistance.RISCV64 (Site)

def afterHandler (c : Command) := site (commandEdge c) + 4
def backCode (c : Command) : List Instruction :=
  [⟨.jump (444 - BitVec.ofNat 64 (afterHandler c)),2⟩]

def backIndex (c : Command) : Nat :=
  match c with
  | .datagram _ => 150
  | .addNode _ => 154
  | .lookup _ => 159
  | _ => 163

theorem back_fragment (l : LinkLayout) (c : Command)
    (pc : s.pc = base + BitVec.ofNat 64 (afterHandler c)) :
    Fragment l base s ((backCode c).map ordinary) := by
  apply Fragment.atIndex l (backIndex c) (afterHandler c) ((backCode c).map ordinary) _ trivial pc
  cases c <;> simp only [backCode,afterHandler,commandEdge,site,backIndex] <;> cases l <;> rfl

theorem back_effect (c : Command) (pc : s.pc = base + BitVec.ofNat 64 (afterHandler c)) :
    execute ((backCode c).map ordinary) s = { s with pc := base+444 } := by
  change (backCode c).foldl (fun u i => i.step u) s = _
  simp only [backCode,List.foldl_cons,List.foldl_nil,Instruction.step,pc,BitVec.add_assoc]
  congr 1
  bv_omega

end Discv5.Step.RISCV64
