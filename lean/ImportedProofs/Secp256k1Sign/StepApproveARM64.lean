import ImportedProofs.Secp256k1Sign.StepSurveyARM64
import ImportedProofs.Secp256k1Sign.StepQueueStageARM64
import ImportedProofs.Secp256k1Sign.StepClockEnterARM64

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

structure StartingData (P : Word → Prop) (s : State) (i : Input) : Prop where
  clock : ClockInput (scanning s).mem ((scanning s).readReg64 .x19) ((scanning s).readReg64 .x20) i
  protect : ClockRegion P ((scanning s).readReg64 .x19) ((scanning s).readReg64 .x20)
  keep : ∀ p, StreamBytes (scanning s).mem ((scanning s).readReg64 .x21) i.count p → P p

structure Approved (l : LinkLayout) (base : Word) (t : State) (i : Input) (es : List Event) : Prop where
  initial : t.pc = base+496 ∧ t.status = .Running ∧ (image l base).CodeLoaded t.mem
  clock : ClockInput t.mem (t.readReg64 .x19) (t.readReg64 .x20) i
  capacity : (actionSize t).toNat = i.capacity
  stream : Restart t.mem (t.readReg64 .x21) (limit t) i es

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
    range_effect _ scan.stream.offset scan.stream.size
  refine ⟨⟨exit.1,h.live,h.code⟩,f.clock src.clock src.protect,?_,?_⟩
  · rw [f.actions_eq scan.keep,scan.size]
  · exact f.restart (scan.stream.restart ok r) src.keep

end Discv5.Step.ARM64
