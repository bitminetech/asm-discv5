import ImportedProofs.Secp256k1Sign.StepLeaveCodeRISCV64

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


def success (s : CPU) := execute (successOps.map ordinary) s

def Succeeded (l : LinkLayout) (base : Word) (s : CPU) :=
  Run l base s (successOps.map ordinary) (success s) ∧
    (∃ block : List Site, block.length = (successOps.map ordinary).length ∧ LogicalLocalPath l base s block (success s))

theorem success_effect (pc : s.pc = base+528) :
    (success s).pc = base+530 ∧ ((success s).reg 10) = 0 ∧
    (success s).reg 2 = s.reg 2 ∧ (success s).mem = s.mem ∧
    (success s).reg 3 = s.reg 3 ∧ (success s).reg 4 = s.reg 4 := by
  have eq : success s = (⟨.addi 10 0 0,2⟩ : Instruction).step s := rfl
  rw [eq]
  simp [Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc]

theorem success_run (pc : s.pc = base+528)
    (code : Installed l base s) :
    Succeeded l base s ∧ Installed l base (success s) := by
  have path := success_fragment l pc
  have ran : Run l base s (successOps.map ordinary) (success s) := ⟨code,path,rfl⟩
  obtain ⟨tr,loaded⟩ := ran.replay ⟨.inl rfl,trivial⟩
  exact ⟨⟨ran,tr⟩,loaded⟩

end Discv5.Step.RISCV64
