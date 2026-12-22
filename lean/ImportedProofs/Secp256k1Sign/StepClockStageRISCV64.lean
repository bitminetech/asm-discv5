import ImportedProofs.Secp256k1Sign.StepClockFetchRISCV64
import ImportedProofs.Secp256k1Sign.StepActiveRISCV64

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

structure ClockAccess (l : LinkLayout) (base : Word) (s : CPU) : Prop where
  space : ClockSpace (s.reg 9) (s.reg 20)
  data : Ready (clockOps s) s

structure Clocked (l : LinkLayout) (base : Word) (s t : CPU) : Prop where
  path : Run l base s (clockOps s) t ∧
    (∃ block : List Site, block.length = (clockOps s).length ∧ LogicalLocalPath l base s block t)
  frame : BeforeReseed base s t (now s)
  clock : ClockWords t.mem (s.reg 9) (s.reg 20) (s.reg 21) (now s)
  code : Installed l base t

theorem ClockAccess.run (g : ClockAccess l base s)
    (initial : s.pc = base+386 ∧ Installed l base s) :
    Clocked l base s (execute (clockOps s) s) := by
  obtain ⟨pc,code⟩ := initial
  obtain ⟨path,f,c,loaded,block⟩ :=
    clock_fetch pc code g.data g.space
  exact ⟨⟨path,block⟩,f,c,loaded⟩

end Discv5.Step.RISCV64
