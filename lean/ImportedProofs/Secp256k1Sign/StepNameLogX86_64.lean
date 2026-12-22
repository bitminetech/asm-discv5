import ImportedProofs.Secp256k1Sign.StepNamePairX86_64
import ImportedProofs.Secp256k1Sign.StepAdvancePairX86_64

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

variable {x y v w : Cpu} {k : Nat} {exec : Word → Prop}

abbrev NameTrace := List OwnedKey.X86_64.Access × List Instr

inductive NameLog (l : LinkLayout) (base : Word) (n : Nat) (s : Cpu) :
    Cpu → Option NameTrace → Prop where
  | skip (other : s.rip ≠ base+406) : NameLog l base n s s none
  | call {u auth trace} (pc : s.rip = base+406)
      (child : KeyRun l base s u n auth trace) :
      NameLog l base n s (keyResume u) (some (trace,(keyPath u.regs.rax)))

theorem Resumed.log (h : Resumed l base n s t) : ∃ tr, NameLog l base n s t tr := by
  cases h with
  | skip other => exact ⟨_,.skip other⟩
  | call pc _ _ child => exact ⟨_,.call pc child⟩

theorem NameLog.same {a d}
    (one : NameLog l base n s t a) (two : NameLog l base n x y d)
    (left : NameRequest base v s b p n) (right : NameRequest base w x b p n)
    (addr : position v = position w) (stack : s.regs.rsp = x.regs.rsp) :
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
    (execute (visitPath s b p n) s).regs.rsp = s.regs.rsp :=
  (visit s base first.1 first.2.toPending r.live r.bad r.ok r.port r.safe r.full).1.stack

theorem Round.stack_after (r : Round l base b s p n t) (first : inScan base b s p n) :
    t.regs.rsp = s.regs.rsp := by
  have stack := r.stack_before first
  cases r.replay with
  | skip => exact stack
  | call _ _ _ child =>
    have f := child.resumed (P := Within (position (execute (visitPath s b p n) s)) n)
      (by rintro _ ⟨k,hk,rfl⟩; exact child.region k hk) r.bad r.ok
    exact f.stack.trans stack

theorem continued.stack (h : continued l exec base b s p n k t)
    (first : inScan base b s p n) : t.regs.rsp = s.regs.rsp := by
  cases h with
  | @advance u _ _ r _ pc live back apart _ _ =>
    have next := next_effect u base pc live back
    rw [next.args]; exact r.stack_after first

theorem Round.same_name {a d}
    (one : Round l base b s p n x) (two : Round l base b t p n y)
    (left : inScan base b s p n) (right : inScan base b t p n)
    (endEq : limit s = limit t) (stack : s.regs.rsp = t.regs.rsp)
    (log : NameLog l base n (execute (visitPath s b p n) s) x a)
    (other : NameLog l base n (execute (visitPath t b p n) t) y d) : a = d := by
  refine log.same other (one.name_request left) (two.name_request right) ?_ ?_
  · apply BitVec.eq_of_toNat_eq
    have ix := left.2.position
    have iy := right.2.position
    rw [endEq] at ix
    omega
  · rw [one.stack_before left,two.stack_before right,stack]

end Discv5.Step.X86_64
