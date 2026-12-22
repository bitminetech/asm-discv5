import ImportedProofs.Secp256k1Sign.StepLeaveRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

def scratchBytes (s : CPU) : Nat := scratchSize (opened s)

structure Survey (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s t : CPU) (i : Input) : Prop where
  run : PreflightRun l base s i.events i.count t
  verdict : CapacityExit t base i.check
  stack : t.reg 2 = s.reg 2 - 112
  code : Installed l base t
  saved : Stable P (opened s) t
  checked : 65536 ≤ i.scratch → ScanFrame P (scanning s) t

structure SurveyAccess (P : Word → Prop) (l : LinkLayout) (base : Word)
    (s : CPU) (i : Input) : Prop where
  size : scratchBytes s = i.scratch
  scan : 65536 ≤ i.scratch → ScanInputs P l base s i.events i.count i.capacity

theorem Begin.test_frame (h : Begin l base s) :
    (testedScratch s).reg 2 = s.reg 2 - 112 ∧
    (testedScratch s).mem = (opened s).mem := by
  have f : Opened s (opened s) := open_frame s
  have ip : (opened s).pc = base+40 := f.pc.trans (by rw [h.pc])
  have kept := (scratch_effect _ base ip).2.2
  exact ⟨kept.stack.trans f.stack,kept.memory⟩

theorem Begin.scan_frame (h : Begin l base s)
    (_g : SurveyAccess P l base s i) (_space : 65536 ≤ i.scratch) :
    (scanning s).reg 2 = s.reg 2 - 112 ∧ Stable P (opened s) (scanning s) := by
  obtain ⟨stack,mem⟩ := h.test_frame
  have r : Range (testedScratch s) (scanning s) := range_effect _
  refine ⟨r.stack.trans stack,?_⟩
  intro q _
  rw [r.memory,mem]

theorem Begin.survey (h : Begin l base s)
    (g : SurveyAccess P l base s i) :
    ∃ t, Survey P l base s t i := by
  have size : scratchSize (opened s) = i.scratch := g.size
  obtain ⟨t,run,exit,kept⟩ := h.checked (fun space => g.scan (by rwa [← size]))
  rw [size,← Input.check] at exit
  rw [size] at kept
  refine ⟨t,run,exit,?_,?_,?_,kept⟩
  all_goals
    by_cases room : 65536 ≤ i.scratch
    · have space : 65536 ≤ scratchSize (opened s) := by rwa [size]
      have f := kept room
      obtain ⟨stack,mem⟩ := h.scan_frame g room
      first
      | exact f.stack.trans stack
      | exact mem.trans f.memory
      | obtain ⟨_,_,path⟩ := run
        rw [if_neg (Nat.not_lt.mpr space)] at path
        obtain ⟨_,u,_,_,last,_⟩ := path
        apply last.code.unchanged
        rw [← last.result,capacityOps]
        split
        next ip => exact (budget_effect _ base ip).2.2.memory
        · rfl
    · have small : scratchSize (opened s) < 65536 := by rw [size];omega
      obtain ⟨_,_,path⟩ := run
      rw [if_pos small] at path
      subst t
      obtain ⟨stack,mem⟩ := h.test_frame
      obtain ⟨_,_,_,_,code⟩ := h.fetch
      first | exact stack | exact code | exact fun _ _ => by rw [mem]

end Discv5.Step.RISCV64
