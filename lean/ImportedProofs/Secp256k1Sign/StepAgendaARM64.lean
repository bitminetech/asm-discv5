import ImportedProofs.Secp256k1Sign.StepDrainARM64
import ImportedProofs.Secp256k1Sign.StepFirstRoundARM64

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

structure AtTimers (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s t : State) (i : Input) (es : List Event) : Prop where
  path : Drained l base (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) s
    (es.map (dispatch i.node i.events)) t
  tour : Tour l base (s.sp) ((s.readReg64 .x19)) ((s.readReg64 (.gpr 22))) ((s.readReg64 (.gpr 23))) i.node i.events s 0 i.count es t
  worklist : (es.map (dispatch i.node i.events)).filterMap id = (Discv5.Step.start i es).work
  bound : es.length * 16 ≤ i.count
  pc : t.pc = base+660
  stack : t.sp = s.sp
  scratch : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  live : t.status = .Running
  code : (image l base).CodeLoaded t.mem
  kept : Stable P s t

theorem FirstRound.process (f : FirstRound base s i es)
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running)
    (g : StreamAccess P l base (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) i.node i.events s i.count es) :
    ∃ t, AtTimers P l base s t i es := by
  have loop : LoopAt l base (s.sp) (s.readReg64 (.gpr 22)) s i.events 0 i.count es :=
    ⟨f.pc,rfl,rfl,live,code,f.stream⟩
  obtain ⟨t,path,tour,kept,k,r,last⟩ := g.drain .start loop
  refine ⟨t,path,tour,?_,f.stream.checked.extent.2.1,?_,last.stack,last.scratch,
    last.live,last.code,kept⟩
  · simp [List.filterMap_map,Discv5.Step.start,commands]
  · simpa using last.pc

end Discv5.Step.ARM64
