import ImportedProofs.Secp256k1Sign.WhoStartX86_64
import ImportedProofs.Secp256k1Sign.WhoPublic

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RequestFind.X86_64 (Authority)

set_option maxRecDepth 46000
set_option maxHeartbeats 4400000

def dispatch (l : LinkLayout) (i : Input) (s : Cpu) :=
  let u := execute (block l (.test .found)) s
  if (find i).isSome then execute (block l (.test .pending)) u else u

structure Decision (base : Val) (i : Input) (s t : Cpu) : Prop where
  next : t.rip = base + (if (waiting i).isSome then 51 else 593)
  kept : t.regs.r15 = s.regs.r15
  stack : t.regs.rsp = s.regs.rsp
  mem : t.mem = s.mem
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  slot : ∀ k, find i = some k → t.regs.rbx = pointer i

variable {i j : Input} {base sp start : Val} {p q : Authority}
  {m n : Cpu} {xs : List RequestFind.X86_64.Access}

theorem Lookup.Ran.decide_request (l : LinkLayout)
    (h : Lookup.Ran p base sp (start + 29) i m n xs)
    (targetOK : canonical (start + 593) = true)
    (fits : i.layout.state.toNat + 245392 ≤ 2^64) :
    Decision start i n (dispatch l i n) := by
  let u := execute (block l (.test .found)) n
  obtain ⟨pc,live,regs,mem,df⟩ := h.test l start targetOK
  rw [dispatch]
  cases f : find i with
  | none =>
    rw [pointer_zero f,if_pos rfl] at pc
    rw [if_neg (by decide)]
    exact ⟨by rw [pc];simp [waiting,f],by rw [regs],by rw [regs],mem,live,df,by simp [f]⟩
  | some k =>
    rw [if_neg (pointer_active f fits)] at pc
    simp only [Option.isSome,↓reduceIte,pending_decoded]
    obtain ⟨next,memory,ok,slot,kept,stack,flags⟩ := pending_check u start live pc targetOK
    have result : u.regs.rax = pointer i := by unfold u;rw [regs,h.result]
    refine ⟨?_,kept.trans (congrArg (·.r15) regs),stack.trans (congrArg (·.rsp) regs),
      memory.trans mem,ok,flags.trans df,fun _ _ => slot.trans result⟩
    rw [next,result,show u.mem = n.mem from mem];erw [h.marker f]
    by_cases mark : (slots i k).marker = 1 <;> simp [waiting,f,mark]

theorem Decision.same_pc {s t u w : Cpu} {other : Val}
    (left : Decision start i s u) (right : Decision other j t w)
    (pc : start = other) (pub : SearchPublic i j) : u.rip = w.rip := by
  rw [left.next,right.next,pc,pub.waiting_eq]

theorem Launch.pair {l : LinkLayout} {s t : Cpu}
    (left : Launch p l s i) (right : Launch q l t j)
    (pc : s.rip = t.rip) (stack : s.regs.rsp = t.regs.rsp) (pub : SearchPublic i j)
    (exitOK : canonical (s.rip + 593) = true)
    (fits : i.layout.state.toNat + 245392 ≤ 2^64) :
    ∃ u w trace,
      Lookup.Ran p (target l s.rip .findRequest) (s.regs.rsp - 64) (s.rip + 29)
        i (toLookup l s) u trace ∧
      Lookup.Ran q (target l t.rip .findRequest) (t.regs.rsp - 64) (t.rip + 29)
        j (toLookup l t) w trace ∧
      Decision s.rip i u (dispatch l i u) ∧ Decision t.rip j w (dispatch l j w) ∧
      (dispatch l i u).rip = (dispatch l j w).rip := by
  have b' := right.loan
  rw [← pc,← stack] at b'
  obtain ⟨u,w,trace,first,second⟩ := left.loan.pair b' pub
  rw [pc,stack] at second
  have a' := first.decide_request l exitOK fits
  have c' := second.decide_request l (pc ▸ exitOK) (pub.state ▸ fits)
  exact ⟨u,w,trace,first,second,a',c',a'.same_pc c' pc pub⟩

end Discv5.OnWhoareyou.X86_64
