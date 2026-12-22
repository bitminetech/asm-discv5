import ImportedProofs.Secp256k1Sign.StepTourPairARM64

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

variable {w v : State} {Q : Word → Prop} {j : Input}

theorem TourEnd.timers (h : TourEnd P l base (s.sp) (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) i.node i.events s 0 i.count es t)
    (f : FirstRound base s i es) : AtTimers P l base s t i es := by
  obtain ⟨path,tour,kept,k,r,last⟩ := h
  refine ⟨path,tour,?_,f.stream.checked.extent.2.1,?_,last.stack,last.scratch,
    last.live,last.code,kept⟩
  · simp [List.filterMap_map,Discv5.Step.start,commands]
  · simpa using last.pc

def QueuePublic (P Q : Word → Prop) (l : LinkLayout) (base : Word) (s w : State)
    (i : Input) (es : List Event) :=
  StreamPublic P Q l base (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) (w.readReg64 .x19) (w.readReg64 (.gpr 22)) (w.readReg64 (.gpr 23)) i.node i.events s w i.count es

def QueuePair (l : LinkLayout) (base : Word) (s w : State) (i : Input) (es : List Event) (t v : State) :=
  TourPair l base (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) (w.readReg64 .x19) (w.readReg64 (.gpr 22)) (w.readReg64 (.gpr 23)) i.node i.events s w es t v

theorem FirstRound.loop (f : FirstRound base s i es)
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running) :
    LoopAt l base (s.sp) (s.readReg64 (.gpr 22)) s i.events 0 i.count es :=
  ⟨f.pc,rfl,rfl,live,code,f.stream⟩

theorem QueuePublic.pair (pub : QueuePublic P Q l base s w i es)
    (req : SameRequest i j) (f : FirstRound base s i es) (d : FirstRound base w j es)
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running)
    (other : (image l base).CodeLoaded w.mem) (active : w.status = .Running)
    (g : StreamAccess P l base (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) i.node i.events s i.count es)
    (k : StreamAccess Q l base (w.readReg64 .x19) (w.readReg64 (.gpr 22)) (w.readReg64 (.gpr 23)) j.node j.events w j.count es) :
    ∃ t v, AtTimers P l base s t i es ∧ AtTimers Q l base w v j es ∧
      QueuePair l base s w i es t v := by
  have next := d.loop other active
  rw [← req.events,← req.count] at next k
  rw [← req.node] at k
  obtain ⟨t,v,one,two,both⟩ := StreamPublic.pair pub g k .start .start (f.loop code live) next
  rw [req.events,req.count,req.node] at two
  exact ⟨t,v,one.timers f,two.timers d,both⟩

end Discv5.Step.ARM64
