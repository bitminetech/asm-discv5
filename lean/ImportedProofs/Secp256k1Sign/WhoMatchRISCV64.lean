import ImportedProofs.Secp256k1Sign.WhoStartRISCV64
import ImportedProofs.Secp256k1Sign.WhoPublic

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 46000
set_option maxHeartbeats 4400000

def dispatch (i : Input) (s : CPU) :=
  let u := foundTest.step s
  if (find i).isSome then pendingTest.foldl (fun q op => op.step q) u else u

structure Decision (base : Addr) (i : Input) (s t : CPU) : Prop where
  next : t.pc = base + (if (waiting i).isSome then 54 else 510)
  kept : t.reg 26 = s.reg 26
  stack : t.reg 2 = s.reg 2
  mem : t.mem = s.mem
  slot : ∀ k, find i = some k → t.reg 9 = pointer i

variable {i j : Input} {base sp start : Addr} {p q : Placement} {a : TranslatedMemory}
  {m n : RegisterMachine} {xs : List RequestFind.RISCV64.Access}

theorem Lookup.Ran.decide_request (s : CPU)
    (h : Lookup.Ran p base sp (start + 38) i m n xs)
    (v : VirtualState a n s)
    (mapped : ∀ k, find i = some k → a.observed (pointer i + 124) ∧
      a.backing (pointer i + 124) = p.physical (pointer i + 124))
    (fits : i.layout.state.toNat + 245392 ≤ 2^64) :
    Decision start i s (dispatch i s) := by
  obtain ⟨pc,ret⟩ := h.returned start
  have reg := v.regs.gprs 10
  change (n.regs.get? .x10).map id = _ at reg
  simp only [Option.map_id,id_eq,ret] at reg
  have result : s.reg 10#5 = pointer i := (Option.some.inj reg).symm
  have atPC : s.pc = start + 38 := Option.some.inj (v.regs.pc.symm.trans pc)
  rw [dispatch,found_check s start atPC,result]
  cases f : find i with
  | none =>
    simp only [pointer_zero f,Option.isSome,Bool.false_eq_true,↓reduceIte,show (0 : BitVec 64) = 0#64 from rfl]
    exact ⟨by simp [waiting,f],rfl,rfl,rfl,by simp [f]⟩
  | some k =>
    simp only [show pointer i ≠ 0#64 from pointer_active f fits,Option.isSome,↓reduceIte]
    obtain ⟨next,slot,kept,stack,mem⟩ := pending_check {s with pc := start + 42} start rfl
    refine ⟨?_,kept,stack,mem,fun _ _ => slot.trans result⟩
    rw [next]
    change start + (if s.mem.read8 (s.reg 10#5 + 124) = 1#8 then 54 else 510) = _
    have read : s.mem.read8 (pointer i + 124) = (view p n).byteAt (pointer i + 124#64) := by
      rw [← v.ram _ (mapped k f).1,(mapped k f).2]
      rfl
    rw [result,read,h.marker f]
    by_cases mark : (slots i k).marker = 1 <;> simp [waiting,f,mark]

theorem Decision.same_pc {s t u w : CPU} {other : Addr}
    (left : Decision start i s u) (right : Decision other j t w)
    (pc : start = other) (pub : SearchPublic i j) : u.pc = w.pc := by
  rw [left.next,right.next,pc,pub.waiting_eq]

theorem Launch.pair {l : LinkLayout} {s t : CPU} {b : TranslatedMemory}
    (left : Launch a p l s m i) (right : Launch b q l t n j)
    (pc : s.pc = t.pc) (stack : frameSP s = frameSP t) (pub : SearchPublic i j) :
    ∃ u w trace,
      Lookup.Ran p (target l s.pc .findRequest) (frameSP s) (s.pc + 38)
        i m u trace ∧
      Lookup.Ran q (target l t.pc .findRequest) (frameSP t) (t.pc + 38)
        j n w trace := by
  have b' := right.loan
  rw [← pc,← stack] at b'
  obtain ⟨u,w,trace,first,second⟩ := left.loan.pair b' pub
  rw [pc,stack] at second
  exact ⟨u,w,trace,first,second⟩

end Discv5.OnWhoareyou.RISCV64
