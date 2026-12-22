import ImportedProofs.Secp256k1Sign.StepDrainX86_64
import ImportedProofs.Secp256k1Sign.StepFirstRoundX86_64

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

structure AtTimers (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (s t : Cpu) (i : Input) (es : List Event) : Prop where
  path : Drained l A base (s.regs.rbx) (s.regs.r13) (s.regs.r14) s
    (es.map (dispatch i.node i.events)) t
  tour : Tour l A base (s.regs.rsp) (s.regs.rbx) (s.regs.r13) (s.regs.r14) i.node i.events s 0 i.count es t
  worklist : (es.map (dispatch i.node i.events)).filterMap id = (Discv5.Step.start i es).work
  bound : es.length * 16 ≤ i.count
  pc : t.rip = base+692
  stack : t.regs.rsp = s.regs.rsp
  scratch : t.regs.r13 = s.regs.r13
  live : t.ms = none
  code : Installed l A.executable base t
  kept : Stable P s t

theorem FirstRound.process (f : FirstRound base s i es)
    (code : Installed l A.executable base s) (live : s.ms = none)
    (g : StreamAccess P l A base (s.regs.rbx) (s.regs.r13) (s.regs.r14) i.node i.events s i.count es) :
    ∃ t, AtTimers P l A base s t i es := by
  have loop : LoopAt l A base (s.regs.rsp) (s.regs.r13) s i.events 0 i.count es :=
    ⟨f.pc,rfl,rfl,live,code,f.stream⟩
  obtain ⟨t,path,tour,kept,k,r,last⟩ := g.drain .start loop
  refine ⟨t,path,tour,?_,f.stream.checked.extent.2.1,?_,last.stack,last.scratch,
    last.live,last.code,kept⟩
  · simp [List.filterMap_map,Discv5.Step.start,commands]
  · simpa using last.pc

end Discv5.Step.X86_64
