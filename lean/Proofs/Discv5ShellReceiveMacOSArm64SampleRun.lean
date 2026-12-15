import Proofs.Discv5ShellReceiveMacOSArm64HorizonRun

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def sampleIns (i : Fin 6) := sampledRawBlock[i.val]'i.isLt

theorem sampled_run {base stop : Address} {s : State} (params : ClockInputs)
    (image : Loaded Linked.words base s.mem) (live : s.status = .Running)
    (pc : s.pc = sitePC base 24) (outside : ∀ i : Slot, sitePC base i.val ≠ stop)
    (aligned : s.spAligned = true)
    (numRead : s.mem.canRead (s.sp + 216) 4 = true)
    (denRead : s.mem.canRead (s.sp + 220) 4 = true)
    (numValue : s.mem.read32 (s.sp + 216) = params.numerator)
    (denValue : s.mem.read32 (s.sp + 220) = params.denominator) :
    let t := machinePrefix base s sampledRawBlock 6
    ∃ trace, trace.length = 6 ∧ Segment base stop s trace t ∧ ClockReads s.sp trace ∧
      t.pc = sitePC base 30 ∧ t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
       t.readReg64 (.gpr 9) = params.numerator.zeroExtend 64 ∧
       t.readReg64 (.gpr 10) = params.units ∧
       t.readReg64 (.gpr 11) = params.raw (s.readReg64 .x0) ∧
       t.readReg64 (.gpr 12) = params.raw (s.readReg64 .x0) / params.units ∧
       t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
       t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) := by
  have load := sample_load base s params aligned numRead denRead numValue denValue
  have block : Block base 24 6 (machinePrefix base s sampledRawBlock) sampleIns := by
    refine ⟨by rw [Linked.length]; decide, pc, live, ?_, ?_, ?_, ?_⟩
    · rintro ⟨n,h⟩
      rcases sixCases ⟨n,h⟩ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [machinePrefix, sampledRawBlock, List.take, List.foldl_cons, List.foldl_nil, load] <;>
        exact image
    · decide +kernel
    · rintro ⟨n,h⟩
      rcases sixCases ⟨n,h⟩ with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rintro ⟨n,h⟩
      change (machinePrefix base s sampledRawBlock (n+1)).pc =
        (machinePrefix base s sampledRawBlock n).pc + 4 ∧
        (machinePrefix base s sampledRawBlock (n+1)).status = (machinePrefix base s sampledRawBlock n).status
      rcases sixCases ⟨n,h⟩ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [machinePrefix, sampledRawBlock, List.take, List.foldl_cons, List.foldl_nil, load] <;>
        exact ⟨rfl,rfl⟩
  obtain ⟨tr,len,run,next,active,reads⟩ := block.accesses outside (ClockData s.sp) (by
    rintro ⟨n,h⟩
    rcases sixCases ⟨n,h⟩ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨.inr (.inr rfl),rfl⟩
    all_goals exact ⟨.inl rfl,rfl⟩) 6 (by decide)
  have values := sampled_raw_output base s params aligned numRead denRead numValue denValue
  exact ⟨tr,len,run,reads,next,active,values.2.2⟩

end Discv5.ShellReceive.MacOS.ARM64
