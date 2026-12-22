import ImportedProofs.Secp256k1Sign.WhoPrefixX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.SendMessage.X86_64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}


open Discv5.StoreBE.X86_64
open SendMessage.Layout (atOffset)

theorem CounterCall.leave {tr} (h : CounterCall l s i j u)
    (run : PrefixEffect (target l s.rip .storeCounter) u v tr) :
    Sending s i j v ∧ v.rip = s.rip + 358 ∧
    SendMessage.Changes (held i) (byteView u.mem) (byteView v.mem) (atOffset i.layout.scratch 1216 4).Contains := by
  have top : v.regs.rsp = s.regs.rsp - 56 := by
    rw [run.sp,h.stack]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  refine ⟨⟨top,run.live,
    (congrArg (fun z : Regs => z.rbx) run.keep).trans h.slot,
    (congrArg (fun z : Regs => z.rbp) run.keep).trans h.state,
    (congrArg (fun z : Regs => z.r15) run.keep).trans h.work,
    (congrArg (fun z : Regs => z.r12) run.keep).trans h.header,
    (congrArg (fun z : Regs => z.r13) run.keep).trans h.chosen⟩,
    run.run.returns.trans h.back,?_⟩
  intro q _ outside
  apply run.frame
  change ¬ (Discv5.Baseline.Region.mk (u.regs.rdi) ((output u).size)).Contains q
  rw [h.dst,run.width]
  exact outside

theorem CounterCall.pair (a : CounterCall l s i j u) (b : CounterCall l t k j v)
    (pub : SearchPublic i k) (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (left : Entry (target l s.rip .storeCounter) u) (right : Entry (target l t.rip .storeCounter) v) :
    ∃ x y tr, PrefixEffect (target l s.rip .storeCounter) u x tr ∧
      PrefixEffect (target l t.rip .storeCounter) v y tr ∧
      CounterBytes i (byteView x.mem) ∧ CounterBytes k (byteView y.mem) := by
  obtain ⟨x,xs,one,first⟩ := write_counter (l := i.layout) left (by simp [output,a.len]) a.dst a.value
  obtain ⟨y,ys,two,second⟩ := write_counter (l := k.layout) right (by simp [output,b.len]) b.dst b.value
  have same : SamePublic u v := by
    refine ⟨?_,congrArg BitVec.toNat (a.len.trans b.len.symm),?_,?_⟩
    · unfold output
      rw [a.dst,b.dst]
      unfold SendMessage.Layout.nonce atOffset
      rw [pub.context]
    · exact a.stack.trans (by rw [sp]; exact b.stack.symm)
    · exact a.back.trans (by rw [pc]; exact b.back.symm)
  have path := one.run
  rw [pc] at left path
  have eq := (_root_.X86_64.discv5_store_be.equal.publicTrace
    _ _ _ _ _ _ _ left right same path two.run).1
  exact ⟨x,y,xs,one,eq.symm ▸ two,first,second⟩

end Discv5.OnWhoareyou.X86_64
