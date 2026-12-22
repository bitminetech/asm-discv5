import ImportedProofs.Secp256k1Sign.StepBudgetDataRISCV64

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


def saveRows (sp : Word) : ReadRows :=
  [[]] ++ (savedRegs.map fun (_,i) => [Access.write (sp-112 + BitVec.ofNat 64 (i*8)) .double]) ++
    List.replicate 6 []

set_option linter.unusedSimpArgs false in
theorem save_rows (s : CPU) :
    cursorData (prepare.map ordinary) s = saveRows (s.reg 2) := by
  simp (config := {decide := true}) [cursorData,prepare,saves,arguments,savedRegs,saveRows,
    ordinary,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Instruction.step,Op.accesses,CPU.write,CPU.advance,CPU.put,CPU.reg,BitVec.sub_eq_add_neg]

end Discv5.Step.RISCV64
