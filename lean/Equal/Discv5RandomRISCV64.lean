import Requirements.Discv5RandomRISCV64

namespace Discv5.Random.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (NativeABI VirtualState read64_byte)

theorem ExactRun.result {layout ordinary p linked s m history events final}
    (g : Boundary layout ordinary p linked s m)
    (run : ExactRun layout ordinary p linked s m history events final) :
    NativeResult layout s final := by
  obtain ⟨out,effect,view⟩ := run.out
  constructor
  · intro i
    change _ = (Reference.finalCounter (s.mem.read64 (s.reg 10 + 144#64)) (s.reg 12).toNat).extractLsb' _ 8
    rw [← effect.counter,read64_byte]
    exact view.ram _ (g.counter i)
  · intro i hi
    have actual := view.ram _ (g.output i hi)
    exact actual.trans (effect.output i hi)

theorem ExactRun.abi {layout ordinary p linked s m history events final}
    (g : Boundary layout ordinary p linked s m)
    (run : ExactRun layout ordinary p linked s m history events final) :
    Discv5.Reseed.RISCV64.NativeABI m final := by
  obtain ⟨out,effect,view⟩ := run.out
  refine ⟨?_,?_,?_⟩
  · rw [view.regs.pc,g.entry.view.regs.gprs,effect.ret]
  · rw [view.regs.gprs,g.entry.view.regs.gprs,effect.stack]
  · intro slot present live
    rw [view.regs.gprs,g.entry.view.regs.gprs,effect.abi slot present live]

theorem baseline : Discv5.Baseline.Equal requirements where
  reference := by
    intro _ _ _ _ _ _ _ _ _ g run
    exact run.result g
  abi := by
    intro _ _ _ _ _ _ _ _ _ g run
    exact run.abi g
  memorySafety := by
    intro _ _ _ _ _ _ _ _ _ g run
    refine ⟨run.native.physical (fun a own => .inl (g.footprint a own))
      (fun peer h => .inr ⟨peer,h,rfl⟩),?_⟩
    intro a seen stack counter output
    obtain ⟨out,effect,view⟩ := run.out
    exact (view.ram a seen).trans ((effect.frame a stack counter output).trans (g.entry.view.ram a seen).symm)
  termination := by
    intro layout ordinary p linked s m g
    obtain ⟨final,out,events,native,effect,view,_⟩ :=
      run_wrapper g.entry (List.replicate (ticks linked s) none) (List.length_replicate ..)
    exact ⟨final,events,⟨native,⟨out,effect,view⟩⟩⟩
  concurrency := by
    intro _ _ _ _ _ _ history g len
    obtain ⟨final,out,events,native,effect,view,_,ram,_⟩ := run_wrapper g.entry history len
    have run : ExactRun _ _ _ _ _ _ _ _ _ := ⟨native,⟨out,effect,view⟩⟩
    exact ⟨final,events,run,run.result g,run.abi g,ram⟩
  publicTrace := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ publicData left right
    exact left.public right publicData
  disclosure := by
    intro _ _ _ _ _ _ _ s t _ _ _ _ _ _ _ _ a b left right key counter length
    have l := left.result a
    have r := right.result b
    refine ⟨?_,?_⟩
    · intro i
      rw [l.counter i,r.counter i,counter,length]
    · intro i hi
      have valid : i < (t.reg 12).toNat := by rwa [← length]
      rw [l.output i hi,r.output i valid,key,counter]
  timing := by
    intro cost _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ publicData left right
    exact left.timing right publicData cost
  effects := by
    intro _ _ _ _ _ _ history g len
    obtain ⟨final,out,events,native,effect,view,stable,_,effects⟩ := run_wrapper g.entry history len
    exact ⟨final,events,⟨native,⟨out,effect,view⟩⟩,stable,effects⟩

end Discv5.Random.RISCV64

theorem RISCV64.discv5_random.equal :
    Discv5.Baseline.Equal Discv5.Random.RISCV64.requirements :=
  Discv5.Random.RISCV64.baseline
