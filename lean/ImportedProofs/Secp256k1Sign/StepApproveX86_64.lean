import ImportedProofs.Secp256k1Sign.StepSurveyX86_64
import ImportedProofs.Secp256k1Sign.StepQueueStageX86_64
import ImportedProofs.Secp256k1Sign.StepClockEnterX86_64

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

structure StartingData (P : Word → Prop) (s : Cpu) (i : Input) : Prop where
  clock : ClockInput (byteView (scanning s).mem) (scanning s).regs.rbx (scanning s).regs.rbp i
  protect : ClockRegion (ScanningBytes P s) (scanning s).regs.rbx (scanning s).regs.rbp
  keep : ∀ p, StreamBytes (byteView (scanning s).mem) (scanning s).regs.r12 i.count p → P p
  header : ∀ p, Within ((testedScratch s).regs.r12+8) 8 p → ∀ j < 8,
    p ≠ (testedScratch s).regs.rsp + BitVec.ofNat 64 j ∧
    p ≠ (testedScratch s).regs.rsp + 8 + BitVec.ofNat 64 j

structure Approved (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (t : Cpu) (i : Input) (es : List Event) : Prop where
  initial : t.rip = base+537 ∧ t.ms = none ∧ Installed l A.executable base t
  clock : ClockInput (byteView t.mem) t.regs.rbx t.regs.rbp i
  capacity : (actionSize t).toNat = i.capacity
  stream : Restart (byteView t.mem) t.regs.r12 (limit t) i es

theorem Survey.approve (h : Survey P l A base s t i)
    (b : Begin l A base s) (g : SurveyAccess P l A base s i)
    (ok : i.check = .ready es) (src : StartingData P s i) :
    Approved l A base t i es := by
  have space := ((ready_iff _ _).mp ok).1
  have scan := g.scan space
  have f := h.checked space
  have exit := h.verdict
  rw [ok] at exit
  have r : Range (testedScratch s) (scanning s) :=
    range_effect _ b.fetch.2.2.2.1
  refine ⟨⟨exit.1,h.live,h.code⟩,f.clock src.clock src.protect,?_,?_⟩
  · rw [f.actions_eq scan.keep,scan.size]
  · exact f.restart (scan.stream.restart ok r src.header) (fun p hp => .inl (src.keep p hp))
      (fun j hj => .inr ⟨j,hj,rfl⟩)

end Discv5.Step.X86_64
