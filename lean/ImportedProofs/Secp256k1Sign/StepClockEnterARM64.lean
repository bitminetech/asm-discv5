import ImportedProofs.Secp256k1Sign.StepClockKeep
import ImportedProofs.Secp256k1Sign.StepSeedPublicARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

variable {l : LinkLayout} {base : Word} {s t u initial : State} {P : Word → Prop}
  {b : Stream} {p n total visits : Nat}

variable {i : Input} {es : List Event}

theorem ScanFrame.clock (h : ScanFrame P s t)
    (src : ClockInput s.mem (s.readReg64 (.gpr 19)) (s.readReg64 (.gpr 20)) i)
    (keep : ClockRegion P (s.readReg64 (.gpr 19)) (s.readReg64 (.gpr 20))) :
    ClockInput t.mem (t.readReg64 (.gpr 19)) (t.readReg64 (.gpr 20)) i := by
  rw [h.node,h.tick]
  exact src.keep keep h.memory

theorem Begin.clock (h : Begin l base s)
    (size : (scratchSize (opened s)) = i.scratch)
    (g : ScanInputs P l base s i.events i.count i.capacity)
    (ready : i.check = .ready es)
    (src : ClockInput (scanning s).mem ((scanning s).readReg64 (.gpr 19)) ((scanning s).readReg64 (.gpr 20)) i)
    (keep : ClockRegion P ((scanning s).readReg64 (.gpr 19)) ((scanning s).readReg64 (.gpr 20))) :
    ∃ t, PreflightRun l base s i.events i.count t ∧
      t.pc = base+496 ∧ counter t = es.length ∧
      ScanFrame P (scanning s) t ∧ ClockInput t.mem (t.readReg64 (.gpr 19)) (t.readReg64 (.gpr 20)) i ∧
      (actionSize t).toNat = i.capacity ∧ (image l base).CodeLoaded t.mem ∧ t.status = .Running := by
  have space : 65536 ≤ (scratchSize (opened s)) := by
    rw [size]
    exact ((ready_iff _ _).mp ready).1
  obtain ⟨t,run,exit,frame⟩ := h.checked (fun _ => g)
  rw [size,← Input.check,ready] at exit
  have frame := frame space
  refine ⟨t,run,exit.1,exit.2,frame,frame.clock src keep,?_,?_⟩
  · rw [frame.actions_eq g.keep,g.size]
  obtain ⟨_,_,_,live,code⟩ := h.ready space g.stream
  exact ⟨frame.loaded g.text code,frame.live.trans live⟩

end Discv5.Step.ARM64
