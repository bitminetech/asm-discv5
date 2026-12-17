import ImportedProofs.Discv5LookupStart.ARM64Branch

namespace Discv5.CandidateInsert.ARM64
open Arm64 Discv5.Baseline
open Discv5.PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (write64_outside)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {initial s t : State} {op : Instr} {a q : Address}

theorem store8_fixed (r : Reg) (mode : AddrMode)
    (listed : storeSite initial.pc s.pc = true)
    (grant : Granted initial (observe initial.pc s (.str .X64 r mode)))
    (kept : ∀ (m : Memory), fixedRegs (match (evalAddrMode s mode).2 with
      | some (base,v) => (s.setMem m).writeReg64 base v | none => s.setMem m) = fixedRegs s)
    (mem : ∀ (m : Memory), (match (evalAddrMode s mode).2 with
      | some (base,v) => (s.setMem m).writeReg64 base v | none => s.setMem m).mem = m) :
    Safe initial s (.str .X64 r mode) := by
  simp only [observe,listed,if_true] at grant
  have write := (grant.2.2.2 (evalAddrMode s mode).1 8 rfl).2
  simp only [Safe,Program.evalInst,execInstWithSvc,execStr]
  split
  · exact ⟨rfl,fun _ _ => rfl⟩
  split
  · exact ⟨rfl,fun _ _ => rfl⟩
  refine ⟨kept _,?_⟩
  intro q miss
  have e := single_cells (s := s) (s.readReg64 r) write miss
  exact (congrArg (fun m : Memory => m.cells q) (mem _)).trans e

theorem store1_fixed (r : Reg) (mode : AddrMode)
    (listed : storeSite initial.pc s.pc = true)
    (grant : Granted initial (observe initial.pc s (.str .B8 r mode)))
    (kept : ∀ (m : Memory), fixedRegs (match (evalAddrMode s mode).2 with
      | some (base,v) => (s.setMem m).writeReg64 base v | none => s.setMem m) = fixedRegs s)
    (mem : ∀ (m : Memory), (match (evalAddrMode s mode).2 with
      | some (base,v) => (s.setMem m).writeReg64 base v | none => s.setMem m).mem = m) :
    Safe initial s (.str .B8 r mode) := by
  simp only [observe,listed,if_true] at grant
  have write := (grant.2.2.2 (evalAddrMode s mode).1 1 rfl).2
  simp only [Safe,Program.evalInst,execInstWithSvc,execStr]
  split
  · exact ⟨rfl,fun _ _ => rfl⟩
  split
  · exact ⟨rfl,fun _ _ => rfl⟩
  refine ⟨kept _,?_⟩
  intro q miss
  have e := octet_cells (s := s) ((s.readReg64 r).setWidth 8) write miss
  exact (congrArg (fun m : Memory => m.cells q) (mem _)).trans e

theorem plain_jump (d : Address) : Safe initial s (.b d) :=
  ⟨rfl,fun _ _ => rfl⟩

theorem save_registers (d : Address) (r z : Reg)
    (grant : Granted initial (observe initial.pc s (.stp .W64 r z (.PreIndex .sp d)))) :
    Safe initial s (.stp .W64 r z (.PreIndex .sp d)) :=
  pair_fixed r z _ grant (fun _ => rfl) (fun _ => rfl)

end Discv5.CandidateInsert.ARM64
