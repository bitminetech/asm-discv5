import ImportedProofs.Secp256k1Sign.StepFinishRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

def successOps : List Instruction := [⟨.addi 10 0 0,2⟩]
def leaveOps := RecordChange.RISCV64.exitOps

theorem success_fragment (l : LinkLayout) (pc : s.pc = base+528) :
    Fragment l base s (successOps.map ordinary) :=
  .atIndex l 168 528 _ rfl trivial pc

theorem leave_fragment (l : LinkLayout) (pc : s.pc = base+530) :
    Fragment l base s (leaveOps.map ordinary) :=
  .atIndex l 169 530 _ rfl (by repeat
    first | exact trivial | exact ⟨fun _ => rfl,by assumption⟩ | refine ⟨fun _ => rfl,?_⟩) pc

end Discv5.Step.RISCV64
