import ImportedProofs.Secp256k1Sign.StepClockFetchARM64
import ImportedProofs.Secp256k1Sign.StepActiveARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

structure ClockAccess (l : LinkLayout) (base : Word) (s : State) : Prop where
  space : ClockSpace (s.readReg64 .x19) (s.readReg64 (.gpr 22))
  tick : s.mem.canRead (s.readReg64 .x20) 8 = true
  state : s.mem.canRead (s.readReg64 .x19+152) 8 = true
  write : ClockWrites (runDecoded clockTest s)

structure Clocked (l : LinkLayout) (base : Word) (s t : State) : Prop where
  path : Run l base s (decodedEvents (clockTest ++ clockStores) s) t
  frame : BeforeReseed base s t (now s)
  clock : ClockWords t.mem (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) (now s)
  code : (image l base).CodeLoaded t.mem

theorem ClockAccess.run (g : ClockAccess l base s)
    (initial : s.pc = base+496 ∧ s.status = .Running ∧ (image l base).CodeLoaded s.mem) :
    Clocked l base s (runDecoded (clockTest ++ clockStores) s) := by
  obtain ⟨pc,live,code⟩ := initial
  obtain ⟨path,f,c,loaded⟩ :=
    clock_fetch pc live code g.tick g.state g.write g.space
  exact ⟨path,f,c,loaded⟩

end Discv5.Step.ARM64
