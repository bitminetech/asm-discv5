import ImportedProofs.Secp256k1Sign.StepVisitReadsRISCV64
import ImportedProofs.Secp256k1Sign.StepCursorDataRISCV64
import ImportedProofs.Secp256k1Sign.StepNameLogRISCV64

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


variable {x y : CPU} {k : Nat} {xs ys : List Checkpoint}

abbrev ReadRows := List (List Access)

inductive ReadWalk (l : LinkLayout) (base : Word) (b : Stream) :
    CPU → Nat → Nat → CPU → List Checkpoint → List ReadRows → Prop where
  | last {s p n t} (done : stopped l base b s p n t) :
      ReadWalk l base b s p n t [checkpoint s b p n t.pc] [cursorData (visitPath s b p n) s]
  | more {s p n k t v rest tail} (step : continued l base b s p n k t)
      (later : ReadWalk l base b t (p+k) (n-k) v rest tail) :
      ReadWalk l base b s p n v (checkpoint s b p n (base+348) :: rest)
        (cursorData (visitPath s b p n) s :: tail)

theorem Validation.reads (h : Validation l base b s p n t xs) :
    ∃ tr, ReadWalk l base b s p n t xs tr := by
  induction h with
  | last done => exact ⟨_,.last done⟩
  | more step _ ih =>
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.more step tail⟩

variable {a d : List ReadRows}

theorem same_read_rows (left : inScan base b s p n) (right : inScan base b t p n)
    (limitEq : s.reg 23 = t.reg 23) (stack : s.reg 2 = t.reg 2) :
    cursorData (visitPath s b p n) s = cursorData (visitPath t b p n) t := by
  rw [← same_visit left right]
  apply (visit_reads left).same stack
  apply BitVec.eq_of_toNat_eq
  have ix := left.2.position
  have iy := right.2.position
  rw [limitEq] at ix
  omega

theorem ReadWalk.same (one : ReadWalk l base b s p n x xs a)
    (two : ReadWalk l base b t p n y ys d)
    (left : inScan base b s p n) (right : inScan base b t p n)
    (limitEq : s.reg 23 = t.reg 23) (stack : s.reg 2 = t.reg 2) :
    a = d := by
  induction one generalizing t y ys d with
  | last done =>
    cases two with
    | last other => exact congrArg (fun h => [h]) (same_read_rows left right limitEq stack)
    | more step => exact (done.no_step step left right).elim
  | more step _ ih =>
    cases two with
    | last done => exact (done.no_step step right left).elim
    | more after later =>
      have first := same_read_rows left right limitEq stack
      obtain ⟨_,size,xNext,xStop⟩ := step.advance_info left
      obtain ⟨_,size',yNext,yStop⟩ := after.advance_info right
      have spEq := (step.stack left).trans (stack.trans (after.stack right).symm)
      cases size.trans size'.symm
      have tail := ih later xNext yNext (xStop.trans (limitEq.trans yStop.symm)) spEq
      rw [first,tail]

end Discv5.Step.RISCV64
