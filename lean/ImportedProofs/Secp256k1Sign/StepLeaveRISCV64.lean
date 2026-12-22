import ImportedProofs.Secp256k1Sign.StepRestoreRISCV64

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

variable {v : CPU} {status : Word}

/-- Instructions and stack permissions used by the common epilogue. -/
structure ExitAccess (s t : CPU) : Prop where
  aligned : s.reg 1 &&& ~~~(1#64) = s.reg 1
  reads : Ready (leaveOps.map ordinary) t

structure Exited (l : LinkLayout) (base : Word) (s t v : CPU) (status : Word) : Prop where
  run : Run l base t (leaveOps.map ordinary) v ∧
    (∃ block : List Site, block.length = (leaveOps.map ordinary).length ∧ LogicalLocalPath l base t block v)
  abi : RecordChange.RISCV64.WrapperReturnABI s v
  memory : v.mem = t.mem
  result : v.reg 10 = status

structure BeforeExit (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s t : CPU) (status : Word) : Prop where
  pc : t.pc = base+530
  stack : t.reg 2 = s.reg 2 - 112
  result : t.reg 10 = status
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4
  code : Installed l base t
  saved : Stable P (opened s) t

theorem BeforeExit.close (h : BeforeExit P l base s t status)
    (span : HeldStack P s) (g : ExitAccess s t) :
    Exited l base s t (restored t) status := by
  obtain ⟨abi,mem,value⟩ := restore_abi span h.saved h.stack g.aligned h.gp h.tp
  have run : Run l base t (leaveOps.map ordinary) (restored t) :=
    ⟨h.code,leave_fragment l h.pc,rfl⟩
  exact ⟨⟨run,(run.replay g.reads).1⟩,abi,mem,value.trans h.result⟩

end Discv5.Step.RISCV64
