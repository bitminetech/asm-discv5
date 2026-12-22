import ImportedProofs.Secp256k1Sign.StepNamePairARM64
import ImportedProofs.Secp256k1Sign.StepAdvancePairARM64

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

variable {x y v w : State} {k : Nat}

abbrev NameTrace := List OwnedKey.ARM64.Access × List Instr

inductive NameLog (l : LinkLayout) (base : Word) (n : Nat) (s : State) :
    State → Option NameTrace → Prop where
  | skip (other : s.pc ≠ base+380) : NameLog l base n s s none
  | call {u trace} (pc : s.pc = base+380)
      (child : KeyRun l base s u n trace) :
      NameLog l base n s (keyResume u) (some (trace,(keyPath (u.readReg64 .x0))))

theorem Resumed.log (h : Resumed l base n s t) : ∃ tr, NameLog l base n s t tr := by
  cases h with
  | skip other => exact ⟨_,.skip other⟩
  | call pc child => exact ⟨_,.call pc child⟩

theorem NameLog.same {a d}
    (one : NameLog l base n s t a) (two : NameLog l base n x y d)
    (left : NameRequest base v s b p n) (right : NameRequest base w x b p n)
    (addr : position v = position w) (stack : s.sp = x.sp) :
    a = d := by
  cases one with
  | skip other =>
    cases two with
    | skip => rfl
    | call pc => exact (other (left.site.mpr (right.site.mp pc))).elim
  | call pc child =>
    cases two with
    | skip other => exact (other (right.site.mpr (left.site.mp pc))).elim
    | call pc' child' =>
      obtain ⟨trace,path⟩ := child.same child' left right pc pc' addr stack
      rw [trace,path]

theorem Round.stack_before (r : Round l base b s p n t) (first : inScan base b s p n) :
    (runDecoded (visitPath s b p n) s).sp = s.sp :=
  (visit s base first.1 first.2.toPending r.read).1.stack

theorem Round.stack_after (r : Round l base b s p n t) (first : inScan base b s p n) :
    t.sp = s.sp := by
  have stack := r.stack_before first
  cases r.replay with
  | skip => exact stack
  | call pc child =>
    have f := child.resumed (P := Within (position (runDecoded (visitPath s b p n) s)) n)
      (by rintro _ ⟨k,hk,rfl⟩; exact child.region k hk)
    exact f.stack.trans stack

theorem continued.stack (h : continued l base b s p n k t)
    (first : inScan base b s p n) : t.sp = s.sp := by
  cases h with
  | @advance u _ _ r _ pc read _ _ =>
    have next := next_effect u base pc read
    exact next.stack.trans (r.stack_after first)

theorem Round.same_name {a d}
    (one : Round l base b s p n x) (two : Round l base b t p n y)
    (left : inScan base b s p n) (right : inScan base b t p n)
    (endEq : limit s = limit t) (stack : s.sp = t.sp)
    (log : NameLog l base n (runDecoded (visitPath s b p n) s) x a)
    (other : NameLog l base n (runDecoded (visitPath t b p n) t) y d) : a = d := by
  refine log.same other (one.name_request left) (two.name_request right) ?_ ?_
  · apply BitVec.eq_of_toNat_eq
    have ix := left.2.position
    have iy := right.2.position
    rw [endEq] at ix
    omega
  · rw [one.stack_before left,two.stack_before right,stack]

end Discv5.Step.ARM64
