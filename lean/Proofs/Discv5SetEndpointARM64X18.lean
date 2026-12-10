import Proofs.Discv5SetEndpointARM64Effects

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 2000000
set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

private theorem site_zero_x18 (p : Program) (s : State) :
    (p.evalInst instructions[0]! s).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  simp only [instructions, List.getElem!_cons_zero, Program.evalInst, execInstWithSvc, execStp]
  simp only [evalAddrMode, Prod.fst, Prod.snd]
  repeat' split
  all_goals simp [evalAddrMode, State.readReg64, State.writeReg64, State.advancePC,
    State.setMem, State.setStatus, RegFile.read, RegFile.write]


theorem wrapper_sites_x18 (i : Site) (p : Program) (s : State) :
    (p.evalInst instructions[i.val]! s).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  have fit : i.val < instructions.length := by simpa [instructions] using i.isLt
  have member : instructions[i.val]! ∈ instructions := by
    rw [getElem!_pos instructions _ fit]
    exact List.getElem_mem fit
  generalize eq : instructions[i.val]! = ins at *
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Program.evalInst, execInstWithSvc, execLdr, execLdp, execStp,
      execAddSubImm, execLogicalShift, execMoveWide, execCondSelect, evalAddrMode, Prod.fst, Prod.snd]
  all_goals repeat' split
  all_goals simp [State.readReg64, State.writeReg, State.writeReg64, State.writeReg32,
    State.advancePC, State.setMem, State.setPC, State.setPState, State.setStatus, RegFile.read, RegFile.write]

theorem entry_sites_x18 (i : Discv5.EntrySet.ARM64.Site) (p : Program) (s : State) :
    (p.evalInst Discv5.EntrySet.ARM64.instructions[i.val]! s).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  have fit : i.val < Discv5.EntrySet.ARM64.instructions.length := by simpa [Discv5.EntrySet.ARM64.instructions] using i.isLt
  have member : Discv5.EntrySet.ARM64.instructions[i.val]! ∈ Discv5.EntrySet.ARM64.instructions := by
    rw [getElem!_pos Discv5.EntrySet.ARM64.instructions _ fit]
    exact List.getElem_mem fit
  generalize eq : Discv5.EntrySet.ARM64.instructions[i.val]! = ins at *
  simp only [Discv5.EntrySet.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Program.evalInst, execInstWithSvc, execLdr, execStr, execLdp, execStp,
      execAddSubImm, execAddSubShift, execLogicalShift, execMoveWide, execDataProc3,
      evalAddrMode, Prod.fst, Prod.snd]
  all_goals repeat' split
  all_goals simp [State.readReg64, State.writeReg, State.writeReg64, State.writeReg32,
    State.advancePC, State.setMem, State.setPC, State.setPState, State.setStatus, RegFile.read, RegFile.write]


end Discv5.SetEndpoint.ARM64
