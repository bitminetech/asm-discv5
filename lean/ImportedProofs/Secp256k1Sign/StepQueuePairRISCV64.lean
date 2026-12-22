import ImportedProofs.Secp256k1Sign.StepTourPairRISCV64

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

variable {w v : CPU} {Q : Word → Prop} {j : Input}

theorem TourEnd.timers (h : TourEnd P l base (s.reg 2) (s.reg 9) (s.reg 20) (s.reg 21) i.node i.events s 0 i.count es t)
    (f : FirstRound base s i es) : AtTimers P l base s t i es := by
  obtain ⟨path,tour,kept,k,r,last⟩ := h
  refine ⟨path,tour,?_,f.stream.checked.extent.2.1,?_,last.stack,last.scratch,
    last.code,kept⟩
  · simp [List.filterMap_map,Discv5.Step.start,commands]
  · simpa using last.pc

def QueuePublic (P Q : Word → Prop) (l : LinkLayout) (base : Word) (s w : CPU)
    (i : Input) (es : List Event) :=
  StreamPublic P Q l base (s.reg 9) (s.reg 20) (s.reg 21) (w.reg 9) (w.reg 20) (w.reg 21) i.node i.events s w i.count es

def QueuePair (l : LinkLayout) (base : Word) (s w : CPU) (i : Input) (es : List Event) (t v : CPU) :=
  TourPair l base (s.reg 9) (s.reg 20) (s.reg 21) (w.reg 9) (w.reg 20) (w.reg 21) i.node i.events s w es t v

theorem FirstRound.loop (f : FirstRound base s i es)
    (code : Installed l base s) :
    LoopAt l base (s.reg 2) (s.reg 20) s i.events 0 i.count es :=
  ⟨f.pc,rfl,rfl,code,f.stream⟩

theorem QueuePublic.pair (pub : QueuePublic P Q l base s w i es)
    (req : SameRequest i j) (f : FirstRound base s i es) (d : FirstRound base w j es)
    (code : Installed l base s)
    (other : Installed l base w)
    (g : StreamAccess P l base (s.reg 9) (s.reg 20) (s.reg 21) i.node i.events s i.count es)
    (k : StreamAccess Q l base (w.reg 9) (w.reg 20) (w.reg 21) j.node j.events w j.count es) :
    ∃ t v, AtTimers P l base s t i es ∧ AtTimers Q l base w v j es ∧
      QueuePair l base s w i es t v := by
  have next := d.loop other
  rw [← req.events,← req.count] at next k
  rw [← req.node] at k
  obtain ⟨t,v,one,two,both⟩ := StreamPublic.pair pub g k .start .start (f.loop code) next
  rw [req.events,req.count,req.node] at two
  exact ⟨t,v,one.timers f,two.timers d,both⟩

end Discv5.Step.RISCV64
