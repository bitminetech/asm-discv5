import ImportedProofs.Secp256k1Sign.StepNameLogARM64
import ImportedProofs.Secp256k1Sign.StepValidationARM64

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

variable {x y : State} {k : Nat} {xs ys : List Checkpoint}

inductive NamedWalk (l : LinkLayout) (base : Word) (b : Stream) :
    State → Nat → Nat → State → List Checkpoint → List (Option NameTrace) → Prop where
  | last {s p n t log} (done : stopped l base b s p n t)
      (child : NameLog l base n (runDecoded (visitPath s b p n) s) t log) :
      NamedWalk l base b s p n t [checkpoint s b p n t.pc] [log]
  | more {s p n k t v rest a tail} (step : continued l base b s p n k t)
      {u} (round : Round l base b s p n u) (pc : u.pc = base+444)
      (child : NameLog l base n (runDecoded (visitPath s b p n) s) u a)
      (run : RoundRun l base b s p n u)
      (jump : Run l base u (decodedEvents nextCode u) (runDecoded nextCode u))
      (next : t = runDecoded nextCode u)
      (later : NamedWalk l base b t (p+k) (n-k) v rest tail) :
      NamedWalk l base b s p n v (checkpoint s b p n (base+444) :: rest) (a :: tail)

theorem Validation.named (h : Validation l base b s p n t xs) :
    ∃ tr, NamedWalk l base b s p n t xs tr := by
  induction h with
  | last done =>
    obtain ⟨_,log⟩ := done.1.1.replay.log
    exact ⟨_,.last done log⟩
  | more step _ ih =>
    obtain ⟨_,tail⟩ := ih
    have saved := step
    cases step with
    | advance round _ pc _ run jump =>
      obtain ⟨_,log⟩ := round.replay.log
      exact ⟨_,.more saved round pc log run jump rfl tail⟩

variable {a d : List (Option NameTrace)}

theorem NamedWalk.length (one : NamedWalk l base b s p n x xs a) :
    a.length = xs.length := by
  induction one with
  | last => rfl
  | more _ _ _ _ _ _ _ _ ih => exact congrArg Nat.succ ih

theorem NamedWalk.same (one : NamedWalk l base b s p n x xs a)
    (two : NamedWalk l base b t p n y ys d)
    (left : inScan base b s p n) (right : inScan base b t p n)
    (limitEq : limit s = limit t) (stack : s.sp = t.sp) :
    a = d := by
  induction one generalizing t y ys d with
  | last done log =>
    cases two with
    | last other log' =>
      exact congrArg (fun h => [h])
        (done.1.1.same_name other.1.1 left right limitEq stack log log')
    | more step => exact (done.no_step step left right).elim
  | more step round _ log _ _ _ _ ih =>
    cases two with
    | last done => exact (done.no_step step right left).elim
    | more after other _ log' _ _ _ later =>
      have first := round.same_name other left right limitEq stack log log'
      obtain ⟨_,size,xNext,xStop⟩ := step.advance_info left
      obtain ⟨_,size',yNext,yStop⟩ := after.advance_info right
      have spEq := (step.stack left).trans (stack.trans (after.stack right).symm)
      cases size.trans size'.symm
      have tail := ih later xNext yNext (xStop.trans (limitEq.trans yStop.symm)) spEq
      rw [first,tail]

end Discv5.Step.ARM64
