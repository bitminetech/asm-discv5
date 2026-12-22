import ImportedProofs.Secp256k1Sign.StepRouteDataRISCV64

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

def queueRows (output events : Word) : ReadRows :=
  [[],[Access.write (output+8) .double],[Access.write (output+16) .double],[Access.read (events+8) .double],[]]

theorem queue_data (s : CPU) :
    cursorData (queueCode.map ordinary) s = queueRows (s.reg 21) (s.reg 19) := by
  simp (config := {decide := true}) [queueCode,rangeCode,queueRows,cursorData,ordinary,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Instruction.step,Op.accesses,CPU.write,CPU.advance,CPU.put,CPU.reg]

def storeRows (root work : Word) : ReadRows :=
  [[Access.write (root+152) .double],[Access.write (work+24) .double],[Access.write (work+8) .double],[Access.write (work+16) .double],[],[]]

theorem store_data (s : CPU) :
    cursorData (clockStores.map ordinary) s = storeRows (s.reg 9) (s.reg 20) := by
  simp (config := {decide := true}) [clockStores,storeRows,cursorData,ordinary,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Instruction.step,Op.accesses,CPU.write,CPU.advance,CPU.put,CPU.reg]

def timeRows (tick root : Word) (count : Nat) : ReadRows :=
  [[Access.read (tick) .double],[Access.read (root+152) .double],[],[]].take count

theorem time_data (s : CPU) :
    cursorData (timeOps s) s = timeRows (s.reg 18) (s.reg 9) (timeOps s).length := by
  unfold timeOps
  split <;> simp (config := {decide := true}) [clockTest,restorePrior,timeRows,cursorData,ordinary,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Instruction.step,Op.accesses,CPU.write,CPU.advance,CPU.put,CPU.reg]

end Discv5.Step.RISCV64
