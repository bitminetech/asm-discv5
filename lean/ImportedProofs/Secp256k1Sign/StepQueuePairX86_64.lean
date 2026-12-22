import ImportedProofs.Secp256k1Sign.StepTourPairX86_64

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

variable {w v : Cpu} {Q : Word → Prop} {j : Input}

theorem TourEnd.timers (h : TourEnd P l A base (s.regs.rsp) s.regs.rbx (s.regs.r13) s.regs.r14 i.node i.events s 0 i.count es t)
    (f : FirstRound base s i es) : AtTimers P l A base s t i es := by
  obtain ⟨path,tour,kept,k,r,last⟩ := h
  refine ⟨path,tour,?_,f.stream.checked.extent.2.1,?_,last.stack,last.scratch,
    last.live,last.code,kept⟩
  · simp [List.filterMap_map,Discv5.Step.start,commands]
  · simpa using last.pc

def QueuePublic (P Q : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s w : Cpu)
    (i : Input) (es : List Event) :=
  StreamPublic P Q l A base s.regs.rbx (s.regs.r13) s.regs.r14 w.regs.rbx (w.regs.r13) w.regs.r14 i.node i.events s w i.count es

def QueuePair (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (s w : Cpu) (i : Input) (es : List Event) (t v : Cpu) :=
  TourPair l A base s.regs.rbx (s.regs.r13) s.regs.r14 w.regs.rbx (w.regs.r13) w.regs.r14 i.node i.events s w es t v

theorem FirstRound.loop (f : FirstRound base s i es)
    (code : Installed l A.executable base s) (live : s.ms = none) :
    LoopAt l A base (s.regs.rsp) (s.regs.r13) s i.events 0 i.count es :=
  ⟨f.pc,rfl,rfl,live,code,f.stream⟩

theorem QueuePublic.pair (pub : QueuePublic P Q l A base s w i es)
    (req : SameRequest i j) (f : FirstRound base s i es) (d : FirstRound base w j es)
    (code : Installed l A.executable base s) (live : s.ms = none)
    (other : Installed l A.executable base w) (active : w.ms = none)
    (g : StreamAccess P l A base s.regs.rbx (s.regs.r13) s.regs.r14 i.node i.events s i.count es)
    (k : StreamAccess Q l A base w.regs.rbx (w.regs.r13) w.regs.r14 j.node j.events w j.count es) :
    ∃ t v, AtTimers P l A base s t i es ∧ AtTimers Q l A base w v j es ∧
      QueuePair l A base s w i es t v := by
  have next := d.loop other active
  rw [← req.events,← req.count] at next k
  rw [← req.node] at k
  obtain ⟨t,v,one,two,both⟩ := StreamPublic.pair pub g k .start .start (f.loop code live) next
  rw [req.events,req.count,req.node] at two
  exact ⟨t,v,one.timers f,two.timers d,both⟩

end Discv5.Step.X86_64
