import ImportedProofs.Secp256k1Sign.StepSurveyRISCV64
import ImportedProofs.Secp256k1Sign.StepQueueStageRISCV64
import ImportedProofs.Secp256k1Sign.StepClockEnterRISCV64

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

structure StartingData (P : Word → Prop) (s : CPU) (i : Input) : Prop where
  clock : ClockInput (scanning s).mem ((scanning s).reg 9) ((scanning s).reg 18) i
  protect : ClockRegion P ((scanning s).reg 9) ((scanning s).reg 18)
  keep : ∀ p, StreamBytes (scanning s).mem ((scanning s).reg 19) i.count p → P p

structure Approved (l : LinkLayout) (base : Word) (t : CPU) (i : Input) (es : List Event) : Prop where
  initial : t.pc = base+386 ∧ Installed l base t
  clock : ClockInput t.mem (t.reg 9) (t.reg 18) i
  capacity : (actionSize t).toNat = i.capacity
  stream : Restart t.mem (t.reg 19) (t.reg 23) i es

theorem Survey.approve (h : Survey P l base s t i)
    (g : SurveyAccess P l base s i)
    (ok : i.check = .ready es) (src : StartingData P s i) :
    Approved l base t i es := by
  have space := ((ready_iff _ _).mp ok).1
  have scan := g.scan space
  have f := h.checked space
  have exit := h.verdict
  rw [ok] at exit
  have r : Range (testedScratch s) (scanning s) :=
    range_effect _
  refine ⟨⟨exit.1,h.code⟩,f.clock src.clock src.protect,?_,?_⟩
  · rw [f.actions_eq scan.keep,scan.size]
  · exact f.restart (scan.stream.restart ok r) src.keep

end Discv5.Step.RISCV64
