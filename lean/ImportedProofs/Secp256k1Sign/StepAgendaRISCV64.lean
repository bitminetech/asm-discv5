import ImportedProofs.Secp256k1Sign.StepDrainRISCV64
import ImportedProofs.Secp256k1Sign.StepFirstRoundRISCV64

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

structure AtTimers (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s t : CPU) (i : Input) (es : List Event) : Prop where
  path : Drained l base (s.reg 9) (s.reg 20) (s.reg 21) s
    (es.map (dispatch i.node i.events)) t
  tour : Tour l base (s.reg 2) ((s.reg 9)) ((s.reg 20)) ((s.reg 21)) i.node i.events s 0 i.count es t
  worklist : (es.map (dispatch i.node i.events)).filterMap id = (Discv5.Step.start i es).work
  bound : es.length * 16 ≤ i.count
  pc : t.pc = base+516
  stack : t.reg 2 = s.reg 2
  scratch : t.reg 20 = s.reg 20
  code : Installed l base t
  kept : Stable P s t

theorem FirstRound.process (f : FirstRound base s i es)
    (code : Installed l base s)
    (g : StreamAccess P l base (s.reg 9) (s.reg 20) (s.reg 21) i.node i.events s i.count es) :
    ∃ t, AtTimers P l base s t i es := by
  have loop : LoopAt l base (s.reg 2) (s.reg 20) s i.events 0 i.count es :=
    ⟨f.pc,rfl,rfl,code,f.stream⟩
  obtain ⟨t,path,tour,kept,k,r,last⟩ := g.drain .start loop
  refine ⟨t,path,tour,?_,f.stream.checked.extent.2.1,?_,last.stack,last.scratch,
    last.code,kept⟩
  · simp [List.filterMap_map,Discv5.Step.start,commands]
  · simpa using last.pc

end Discv5.Step.RISCV64
