import ImportedProofs.Secp256k1Sign.StepClockFetchX86_64
import ImportedProofs.Secp256k1Sign.StepActiveX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

structure ClockAccess (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s : Cpu) : Prop where
  space : ClockSpace s.regs.rbx s.regs.r13
  sep : ∀ p, A.executable p → ¬A.writable p
  data : DataGrants A (clockTest ++ clockStores) s

structure Clocked (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s t : Cpu) : Prop where
  path : ∃ events, Replay A s (clockTest ++ clockStores) events t
  frame : BeforeReseed base s t (now s)
  clock : ClockWords (byteView t.mem) s.regs.rbx s.regs.r13 s.regs.r14 (now s)
  code : Installed l A.executable base t

theorem ClockAccess.run (g : ClockAccess l A base s)
    (initial : s.rip = base+537 ∧ s.ms = none ∧ Installed l A.executable base s) :
    Clocked l A base s (execute (clockTest ++ clockStores) s) := by
  obtain ⟨pc,live,code⟩ := initial
  obtain ⟨f,c,loaded,path⟩ :=
    clock_fetch pc live code g.sep g.data g.space
  exact ⟨path,f,c,loaded⟩

end Discv5.Step.X86_64
