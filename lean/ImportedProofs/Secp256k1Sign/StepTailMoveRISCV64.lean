import ImportedProofs.Secp256k1Sign.StepAgendaRISCV64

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


def tailEdge (wake : Bool) : Edge := if wake then .wakeup else .timers

def beforeTail (wake : Bool) : Nat := if wake then 522 else 516

def tailMove : List Instruction :=
  [⟨.add 10 0 20,2⟩]

def placed (s : CPU) := execute (tailMove.map ordinary) s

theorem tail_fragment (l : LinkLayout) (wake : Bool)
    (pc : s.pc = base + BitVec.ofNat 64 (beforeTail wake)) :
    Fragment l base s (tailMove.map ordinary) := by
  cases wake
  · exact .atIndex l 164 516 _ rfl trivial pc
  · exact .atIndex l 166 522 _ rfl trivial pc

theorem placed_effect (s : CPU) :
    placed s =
      (s.advance 2).put 10 (s.reg 20) := by
  change (⟨.add 10 0 20,2⟩ : Instruction).step s = _
  simp [Instruction.step,CPU.reg,CPU.advance,CPU.put]

def Moved (l : LinkLayout) (base : Word) (s : CPU) :=
  Run l base s (tailMove.map ordinary) (placed s) ∧
    (∃ block : List Site, block.length = (tailMove.map ordinary).length ∧ LogicalLocalPath l base s block (placed s))

theorem placed_run (wake : Bool)
    (pc : s.pc = base + BitVec.ofNat 64 (beforeTail wake))
    (code : Installed l base s) :
    Moved l base s ∧ Installed l base (placed s) := by
  have path := tail_fragment l wake pc
  have ran : Run l base s (tailMove.map ordinary) (placed s) := ⟨code,path,rfl⟩
  obtain ⟨tr,loaded⟩ := ran.replay ⟨.inl rfl,trivial⟩
  exact ⟨⟨ran,tr⟩,loaded⟩

end Discv5.Step.RISCV64
