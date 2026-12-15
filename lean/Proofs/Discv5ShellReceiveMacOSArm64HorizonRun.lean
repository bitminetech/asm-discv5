import Proofs.Discv5ShellReceiveMacOSArm64ClockMachine
import Proofs.Discv5ShellReceiveMacOSArm64ClockReads

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def machinePrefix (base : Address) (s : State) (block : List Instr) (n : Nat) : State :=
  (block.take n).foldl (fun t i => (linkedProgram base).evalInst i t) s

theorem sixCases (i : Fin 6) : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
    i.val = 4 ∨ i.val = 5 := by have := i.isLt; omega

def horizonIns (i : Fin 6) := horizonBlock[i.val]'i.isLt

theorem horizon_run {base stop : Address} {s : State} (params : ClockInputs)
    (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 13) (outside : ∀ i : Slot, sitePC base i.val ≠ stop)
    (aligned : s.spAligned = true) (readable : s.mem.canRead (s.sp + 220) 4 = true)
    (denominator : s.mem.read32 (s.sp + 220) = params.denominator) :
    let t := machinePrefix base s horizonBlock 6
    ∃ trace, trace.length = 6 ∧ Segment base stop s trace t ∧ ClockReads s.sp trace ∧
      t.pc = sitePC base 19 ∧ t.status = .Running ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ t.readReg64 (.gpr 9) = params.high ∧ t.readReg64 (.gpr 10) = params.units ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  have load := horizon_load base s params aligned readable denominator
  have block : Block base 13 6 (machinePrefix base s horizonBlock) horizonIns := by
    refine ⟨by rw [Linked.length]; decide, pc, live, ?_, ?_, ?_, ?_⟩
    · rintro ⟨n,h⟩
      rcases sixCases ⟨n,h⟩ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [machinePrefix, horizonBlock, List.take, List.foldl_cons, List.foldl_nil, load] <;>
        exact image
    · decide +kernel
    · rintro ⟨n,h⟩
      rcases sixCases ⟨n,h⟩ with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rintro ⟨n,h⟩
      change (machinePrefix base s horizonBlock (n+1)).pc =
        (machinePrefix base s horizonBlock n).pc + 4 ∧
        (machinePrefix base s horizonBlock (n+1)).status = (machinePrefix base s horizonBlock n).status
      rcases sixCases ⟨n,h⟩ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [machinePrefix, horizonBlock, List.take, List.foldl_cons, List.foldl_nil, load] <;>
        exact ⟨rfl,rfl⟩
  obtain ⟨tr,len,run,next,active,reads⟩ := block.accesses outside (ClockData s.sp) (by
    rintro ⟨n,h⟩
    rcases sixCases ⟨n,h⟩ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.inr (.inl rfl),rfl⟩
    all_goals exact ⟨.inl rfl,rfl⟩) 6 (by decide)
  have values := horizon_output base s params aligned readable denominator
  exact ⟨tr,len,run,reads,next,active,values.2.2⟩

end Discv5.ShellReceive.MacOS.ARM64
