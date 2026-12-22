import ImportedProofs.Secp256k1Sign.WhoPrefixARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}


open Discv5.StoreBE.ARM64
open SendMessage.Layout (atOffset)

theorem CounterCall.leave {tr} (h : CounterCall l s i j u)
    (run : PrefixEffect (target l s.pc .storeCounter) u v tr) :
    Sending s i j v ∧ v.pc = s.pc + 344 ∧
    SendMessage.Changes (held i) u.mem v.mem (atOffset i.layout.scratch 1216 4).Contains := by
  refine ⟨⟨run.sp.trans h.stack,run.live,
    (congrArg (fun z : State => z.readReg64 (.gpr 19)) run.keep).trans h.slot,
    (congrArg (fun z : State => z.readReg64 (.gpr 20)) run.keep).trans h.state,
    (congrArg (fun z : State => z.readReg64 (.gpr 28)) run.keep).trans h.work,
    (congrArg (fun z : State => z.readReg64 (.gpr 21)) run.keep).trans h.header,
    (congrArg (fun z : State => z.readReg64 (.gpr 22)) run.keep).trans h.chosen⟩,
    run.run.returns.trans h.back,?_⟩
  intro q _ outside
  apply Crypto.ARM64.Imported.read8_of_cell
  apply run.frame
  change ¬ (Discv5.Baseline.Region.mk (u.readReg64 .x0) ((output u).size)).Contains q
  rw [h.dst,run.width]
  exact outside

theorem CounterCall.pair (a : CounterCall l s i j u) (b : CounterCall l t k j v)
    (pub : SearchPublic i k) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (left : Entry (target l s.pc .storeCounter) u) (right : Entry (target l t.pc .storeCounter) v) :
    ∃ x y tr, PrefixEffect (target l s.pc .storeCounter) u x tr ∧
      PrefixEffect (target l t.pc .storeCounter) v y tr ∧
      CounterBytes i x.mem ∧ CounterBytes k y.mem := by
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
  have eq := (_root_.ARM64.discv5_store_be.equal.publicTrace
    _ _ _ _ _ _ _ _ _ left right same path two.run).2.1
  exact ⟨x,y,xs,one,eq.symm ▸ two,first,second⟩

end Discv5.OnWhoareyou.ARM64
