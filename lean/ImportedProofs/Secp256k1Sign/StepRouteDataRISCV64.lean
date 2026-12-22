import ImportedProofs.Secp256k1Sign.StepBoundarySafeRISCV64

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


set_option linter.unusedSimpArgs false

theorem decisions_data (s : CPU) (k : Word) :
    cursorData (decisions k) s = List.replicate (decisions k).length ([]) ∧
      (decisions k).length ≤ 9 := by
  simp only [decisions,routeTests,choices,checks,argCode]
  split_ifs <;> exact ⟨rfl,by decide⟩

def pollRows : ReadRows := [[]]

theorem poll_data (s : CPU) : cursorData (loopCode.map ordinary) s = pollRows := by
  rfl

def issueRows (cursor : Word) : ReadRows :=
  [[],[Access.read (cursor) .double],[],[Access.read (cursor+8) .double],[],[]]

theorem issue_data (s : CPU) :
    cursorData (issue.map ordinary) s = issueRows (s.reg 22) := by
  simp (config := {decide := true}) [issue,issueRows,cursorData,ordinary,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Instruction.step,Op.accesses,CPU.write,CPU.advance,CPU.put,CPU.reg]

theorem dispatch_data (s : CPU) :
    cursorData (dispatchOps s) s =
      issueRows (s.reg 22) ++ List.replicate (decisions (kindWord s)).length ([]) := by
  rw [dispatchOps,cursorData_append,issue_data,(decisions_data _ _).1]

theorem tail_data (s : CPU) : cursorData (tailMove.map ordinary) s = [[]] := rfl

theorem success_data (s : CPU) : cursorData (successOps.map ordinary) s = [[]] := rfl

end Discv5.Step.RISCV64
