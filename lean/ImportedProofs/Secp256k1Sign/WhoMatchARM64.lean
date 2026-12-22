import ImportedProofs.Secp256k1Sign.WhoStartARM64
import ImportedProofs.Secp256k1Sign.WhoPublic

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)

set_option maxRecDepth 46000
set_option maxHeartbeats 4400000

def dispatch (l : LinkLayout) (i : Input) (s : State) :=
  let u := runDecoded (block l (.test .found)) s
  if (find i).isSome then runDecoded (block l (.test .pending)) u else u

structure Decision (base : Address) (i : Input) (s t : State) : Prop where
  next : t.pc = base + (if (waiting i).isSome then 60 else 556)
  kept : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)
  stack : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = .Running
  slot : ∀ k, find i = some k → t.readReg64 .x19 = pointer i

variable {i j : Input} {base sp start : Address}
  {m n : State} {xs : List RequestFind.ARM64.Access}

theorem Lookup.Ran.decide_request (l : LinkLayout)
    (h : Lookup.Ran () base sp (start + 40) i m n xs)
    (fits : i.layout.state.toNat + 245392 ≤ 2^64) :
    Decision start i n (dispatch l i n) := by
  rw [dispatch,h.test l start]
  cases f : find i with
  | none =>
    simp only [pointer_zero f,Option.isSome,Bool.false_eq_true,↓reduceIte,show (0 : BitVec 64) = 0#64 from rfl]
    exact ⟨by simp [waiting,f],rfl,rfl,rfl,h.completed.2.2,by simp [f]⟩
  | some k =>
    simp only [show pointer i ≠ 0#64 from pointer_active f fits,Option.isSome,↓reduceIte,pending_decoded]
    have read := h.readable f
    rw [← h.result] at read
    obtain ⟨pc,slot,kept,stack,mem,live⟩ := pending_check (n.setPC (start + 44)) start rfl read
    refine ⟨?_,kept,stack,mem,live.trans h.completed.2.2,fun _ _ => slot.trans h.result⟩
    rw [pc]
    change start + (if n.mem.read8 (n.readReg64 .x0 + 124) = 1#8 then 60 else 556) = _
    rw [h.result];erw [h.marker f]
    by_cases mark : (slots i k).marker = 1 <;> simp [waiting,f,mark]

theorem Decision.same_pc {s t u w : State} {other : Address}
    (left : Decision start i s u) (right : Decision other j t w)
    (pc : start = other) (pub : SearchPublic i j) : u.pc = w.pc := by
  rw [left.next,right.next,pc,pub.waiting_eq]

theorem Launch.pair {l : LinkLayout} {s t : State}
    (left : Launch l s i) (right : Launch l t j)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (pub : SearchPublic i j)
    (fits : i.layout.state.toNat + 245392 ≤ 2^64) :
    ∃ u w trace,
      Lookup.Ran () (target l s.pc .findRequest) (s.sp - 96) (s.pc + 40)
        i (toLookup l s) u trace ∧
      Lookup.Ran () (target l t.pc .findRequest) (t.sp - 96) (t.pc + 40)
        j (toLookup l t) w trace ∧
      Decision s.pc i u (dispatch l i u) ∧ Decision t.pc j w (dispatch l j w) ∧
      (dispatch l i u).pc = (dispatch l j w).pc := by
  have b' := right.loan
  rw [← pc,← stack] at b'
  obtain ⟨u,w,trace,first,second⟩ := left.loan.pair b' pub
  rw [pc,stack] at second
  have a' := first.decide_request l fits
  have c' := second.decide_request l (pub.state ▸ fits)
  exact ⟨u,w,trace,first,second,a',c',a'.same_pc c' pc pub⟩

end Discv5.OnWhoareyou.ARM64
