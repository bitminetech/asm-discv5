import ImportedProofs.Secp256k1Sign.StepVisitReadsX86_64
import ImportedProofs.Secp256k1Sign.StepCursorDataX86_64
import ImportedProofs.Secp256k1Sign.StepNameLogX86_64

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

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

variable {x y : Cpu} {k : Nat} {xs ys : List Checkpoint} {exec : Word → Prop}

abbrev ReadRows := List (Option (List DataAccess))

inductive ReadWalk (l : LinkLayout) (exec : Word → Prop) (base : Word) (b : Stream) :
    Cpu → Nat → Nat → Cpu → List Checkpoint → List ReadRows → Prop where
  | last {s p n t} (done : stopped l exec base b s p n t) :
      ReadWalk l exec base b s p n t [checkpoint s b p n t.rip] [cursorData (visitPath s b p n) s]
  | more {s p n k t v rest tail} (step : continued l exec base b s p n k t)
      (later : ReadWalk l exec base b t (p+k) (n-k) v rest tail) :
      ReadWalk l exec base b s p n v (checkpoint s b p n (base+478) :: rest)
        (cursorData (visitPath s b p n) s :: tail)

theorem Validation.reads (h : Validation l exec base b s p n t xs) :
    ∃ tr, ReadWalk l exec base b s p n t xs tr := by
  induction h with
  | last done => exact ⟨_,.last done⟩
  | more step _ ih =>
    obtain ⟨_,tail⟩ := ih
    exact ⟨_,.more step tail⟩

variable {a d : List ReadRows}

theorem same_read_rows (left : inScan base b s p n) (right : inScan base b t p n)
    (limitEq : limit s = limit t) (stack : s.regs.rsp = t.regs.rsp) :
    cursorData (visitPath s b p n) s = cursorData (visitPath t b p n) t := by
  rw [← same_visit left right]
  apply (visit_reads left).same stack
  apply BitVec.eq_of_toNat_eq
  have ix := left.2.position
  have iy := right.2.position
  rw [limitEq] at ix
  omega

theorem ReadWalk.same (one : ReadWalk l exec base b s p n x xs a)
    (two : ReadWalk l exec base b t p n y ys d)
    (left : inScan base b s p n) (right : inScan base b t p n)
    (limitEq : limit s = limit t) (stack : s.regs.rsp = t.regs.rsp) :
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

end Discv5.Step.X86_64
