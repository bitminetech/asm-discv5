import ImportedProofs.Secp256k1Sign.StepClockKeep
import ImportedProofs.Secp256k1Sign.StepSeedPublicX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

variable {l : LinkLayout} {base : Word} {s t : Cpu} {P exec : Word → Prop}
  {initial : Cpu} {b : Stream} {p n total visits : Nat}
variable {A : Crypto.Baseline.Authority}

variable {i : Input} {es : List Event}

theorem ScanFrame.clock (h : ScanFrame P s t)
    (src : ClockInput (Crypto.X86_64.byteView s.mem) (s.regs.rbx) (s.regs.rbp) i)
    (keep : ClockRegion P (s.regs.rbx) (s.regs.rbp)) :
    ClockInput (Crypto.X86_64.byteView t.mem) (t.regs.rbx) (t.regs.rbp) i := by
  rw [h.node,h.tick]
  apply src.keep keep
  intro q hq
  rw [Crypto.X86_64.byteView_read,Crypto.X86_64.byteView_read]
  exact h.memory q hq

theorem Begin.clock (h : Begin l A base s)
    (size : (scratchSize (opened s)).toNat = i.scratch)
    (g : ScanInputs P l A base s i.events i.count i.capacity)
    (ready : i.check = .ready es)
    (src : ClockInput (Crypto.X86_64.byteView (scanning s).mem) ((scanning s).regs.rbx) ((scanning s).regs.rbp) i)
    (keep : ClockRegion P ((scanning s).regs.rbx) ((scanning s).regs.rbp)) :
    ∃ t, PreflightRun l A base s i.events i.count t ∧
      t.rip = base+537 ∧ counter t = es.length ∧
      ScanFrame P (scanning s) t ∧ ClockInput (Crypto.X86_64.byteView t.mem) (t.regs.rbx) (t.regs.rbp) i ∧
      (actionSize t).toNat = i.capacity ∧ Installed l A.executable base t ∧ t.ms = none := by
  have space : 65536 ≤ (scratchSize (opened s)).toNat := by
    rw [size]
    exact ((ready_iff _ _).mp ready).1
  obtain ⟨t,run,exit,frame⟩ := h.checked (fun _ => g)
  rw [size,← Input.check,ready] at exit
  have frame := frame space
  refine ⟨t,run,exit.1,exit.2,frame,frame.clock src keep,?_,?_⟩
  · rw [frame.actions_eq g.keep,g.size]
  obtain ⟨_,_,_,code⟩ := h.ready space g.data g.stream
  exact ⟨code.retained frame.memory g.text,frame.live⟩

end Discv5.Step.X86_64
