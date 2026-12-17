import ImportedProofs.Discv5LookupStart.ARM64Fixed

namespace Discv5.CandidateInsert.ARM64
open Arm64 Discv5.Baseline
open Discv5.PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (write64_outside)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {initial s t : State} {op : Instr} {a q : Address}

theorem branch_fixed (c : CondCode) (delta : Address) :
    Safe initial s (.bCond c delta) := by
  simp only [Safe,Program.evalInst,execInstWithSvc]
  split <;> exact ⟨rfl,fun _ _ => rfl⟩

theorem conditional_fixed (w : Width) (nonzero : Bool) (r : Reg) (delta : Address) :
    Safe initial s (.cbz w nonzero r delta) := by
  simp only [Safe,Program.evalInst,execInstWithSvc]
  split <;> split <;> exact ⟨rfl,fun _ _ => rfl⟩

theorem pair_fixed (r z : Reg) (mode : AddrMode)
    (grant : Granted initial (observe initial.pc s (.stp .W64 r z mode)))
    (kept : ∀ (m : Memory), fixedRegs (match (evalAddrMode s mode).2 with
      | some (base,v) => (s.setMem m).writeReg64 base v | none => s.setMem m) = fixedRegs s)
    (mem : ∀ (m : Memory), (match (evalAddrMode s mode).2 with
      | some (base,v) => (s.setMem m).writeReg64 base v | none => s.setMem m).mem = m) :
    Safe initial s (.stp .W64 r z mode) := by
  have write := (grant.2.2.2 (evalAddrMode s mode).1 16 rfl).2
  simp only [Safe,Program.evalInst,execInstWithSvc,execStp]
  split
  · exact ⟨rfl,fun _ _ => rfl⟩
  split
  · exact ⟨rfl,fun _ _ => rfl⟩
  refine ⟨kept _,?_⟩
  intro q miss
  have e := pair_cells (s := s) (s.readReg64 r) (s.readReg64 z) write miss
  exact (congrArg (fun m : Memory => m.cells q) (mem _)).trans e

end Discv5.CandidateInsert.ARM64
