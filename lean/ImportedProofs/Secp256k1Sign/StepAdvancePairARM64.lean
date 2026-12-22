import ImportedProofs.Secp256k1Sign.StepVisitPairARM64
import ImportedProofs.Secp256k1Sign.StepScanFetchARM64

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

variable {x y : State} {k : Nat}

theorem Round.same_exit (a : Round l base b s p n t) (d : Round l base b x p n y)
    (left : inScan base b s p n) (right : inScan base b x p n) :
    t.pc = y.pc := by
  have one := (a.result left).2
  have two := (d.result right).2
  cases kind : head b p n <;> rw [kind] at one two
  · exact one.1.trans two.1.symm
  · exact one.1.trans two.1.symm
  · exact one.2.1.trans two.2.1.symm

theorem continued.advance_info (step : continued l base b s p n k t)
    (start : inScan base b s p n) :
    (∃ u, Round l base b s p n u ∧ u.pc = base+444) ∧
    k = (event b p).size ∧ inScan base b t (p+k) (n-k) ∧ limit t = limit s := by
  cases step with
  | @advance u size kind r tag pc read _ _ =>
    have progress := more_result start (.advance r tag pc read)
    have keep := (r.result start).1
    have next := next_effect u base pc read
    refine ⟨⟨u,r,pc⟩,?_,progress.2.2.1,next.stop.trans keep.stop⟩
    unfold head at tag
    split at tag
    · contradiction
    split at tag
    · contradiction
    split at tag
    · cases tag; rfl
    · contradiction

theorem stopped.no_step (last : stopped l base b s p n t)
    (step : continued l base b x p n k y)
    (left : inScan base b s p n) (right : inScan base b x p n) : False := by
  obtain ⟨⟨_,r,pc⟩,_⟩ := step.advance_info right
  exact last.1.2 ((last.1.1.same_exit r left right).trans pc)

end Discv5.Step.ARM64
