import ImportedProofs.Secp256k1Sign.StepClockKeep
import ImportedProofs.Secp256k1Sign.StepSeedPublicRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

variable {l : LinkLayout} {base : Word} {s t initial : CPU} {P : Word → Prop}
  {b : Stream} {p n total visits : Nat}

variable {i : Input} {es : List Event}

theorem ScanFrame.clock (h : ScanFrame P s t)
    (src : ClockInput s.mem (s.reg 9) (s.reg 18) i)
    (keep : ClockRegion P (s.reg 9) (s.reg 18)) :
    ClockInput t.mem (t.reg 9) (t.reg 18) i := by
  rw [h.node,h.tick]
  exact src.keep keep h.memory

theorem Begin.clock (h : Begin l base s)
    (size : (scratchSize (opened s)) = i.scratch)
    (g : ScanInputs P l base s i.events i.count i.capacity)
    (ready : i.check = .ready es)
    (src : ClockInput (scanning s).mem ((scanning s).reg 9) ((scanning s).reg 18) i)
    (keep : ClockRegion P ((scanning s).reg 9) ((scanning s).reg 18)) :
    ∃ t, PreflightRun l base s i.events i.count t ∧
      t.pc = base+386 ∧ counter t = es.length ∧
      ScanFrame P (scanning s) t ∧ ClockInput t.mem (t.reg 9) (t.reg 18) i ∧
      (actionSize t).toNat = i.capacity ∧ Installed l base t := by
  have space : 65536 ≤ (scratchSize (opened s)) := by
    rw [size]
    exact ((ready_iff _ _).mp ready).1
  obtain ⟨t,run,exit,frame⟩ := h.checked (fun _ => g)
  rw [size,← Input.check,ready] at exit
  have frame := frame space
  refine ⟨t,run,exit.1,exit.2,frame,frame.clock src keep,?_,?_⟩
  · rw [frame.actions_eq g.keep,g.size]
  obtain ⟨_,_,path⟩ := run
  rw [if_neg (Nat.not_lt.mpr space)] at path
  obtain ⟨_,u,_,_,last,_⟩ := path
  apply last.code.unchanged
  rw [← last.result,capacityOps]
  split
  next ip => exact (budget_effect _ base ip).2.2.memory
  · rfl

end Discv5.Step.RISCV64
