import ImportedProofs.Discv5SendMessage.ARM64Labels

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


def Event.steps : Event → Nat
  | .body tr => tr.length
  | .random tr => tr.length
  | .copy tr => tr.length
  | .find tr => tr.length
  | .storeBE _ => 23
  | .encode tr => tr.instructions
  | .send tr => tr.length

open Discv5.Random.ARM64

def drawBound (d : DrawSite) : Nat :=
  11 + loopSteps d.size + 8

variable {c : Context l i code} {initial : State}

theorem draw_budget {d next e} (h : Observed c initial (.draw d next) e) :
    e.steps ≤ drawBound d := by
  cases h with
  | @draw s child t _ _ _ call _ step =>
    cases step with
    | @random _ _ events entry run =>
      have arg : (child.readReg64 .x2).toNat = d.size :=
        congrArg Crypto.Baseline.Region.bytes call.dest
      rw [Event.steps,(run.result entry).length entry,stepsRequired,arg]
      exact Nat.le_refl _

end Discv5.SendMessage.ARM64
