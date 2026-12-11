import Proofs.Discv5NodeAddRISCV64ScalarFrame
import Proofs.Discv5NodeAddRISCV64PeerRegister

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SetEndpoint.RISCV64 (assignGPR assignGPR_stack regNumber
  branch_form jal_form jalr_form)

theorem scalar_branch_frame {p : Placement} {initial s t : Machine} {a b : regidx}
    {imm : BitVec 13} {op : bop} {pc : Address}
    (frame : Frame p initial s) (atPC : s.regs.get? .PC = some pc)
    (align : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (effect : (execute_BTYPE imm b a op).run s = .ok (.Retire_Success ()) t) :
    Frame p initial t ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  obtain ⟨left,right,_,_,equal⟩ := branch_form atPC align zca effect
  rw [equal]
  split
  · exact ⟨frame.put .nextPC _ rfl, read_put_other _ _ _ _ (by decide)⟩
  · exact ⟨frame,rfl⟩

theorem scalar_jal_frame {p : Placement} {initial s t : Machine} {dst : regidx}
    {imm : BitVec 21} {pc next : Address}
    (frame : Frame p initial s) (atPC : s.regs.get? .PC = some pc)
    (atNext : s.regs.get? .nextPC = some next)
    (align : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (destination : regNumber dst ≠ 3 ∧ regNumber dst ≠ 4)
    (stack : regNumber dst ≠ 2)
    (effect : (execute_JAL imm dst).run s = .ok (.Retire_Success ()) t) :
    Frame p initial t ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  rw [jal_form atPC atNext align zca effect]
  exact ⟨(frame.put .nextPC _ rfl).assign dst next destination, by
    rw [assignGPR_stack,if_neg stack,read_put_other _ _ _ _ (by decide)]⟩

theorem scalar_jalr_frame {p : Placement} {initial s t : Machine} {src dst : regidx}
    {imm : BitVec 12} {next : Address}
    (frame : Frame p initial s) (atNext : s.regs.get? .nextPC = some next)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (elp : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (destination : regNumber dst ≠ 3 ∧ regNumber dst ≠ 4)
    (stack : regNumber dst ≠ 2)
    (effect : (execute_JALR imm src dst).run s = .ok (.Retire_Success ()) t) :
    Frame p initial t ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  obtain ⟨_,_,equal⟩ := jalr_form atNext zca elp effect
  rw [equal]
  exact ⟨(frame.put .nextPC _ rfl).assign dst next destination, by
    rw [assignGPR_stack,if_neg stack,read_put_other _ _ _ _ (by decide)]⟩

end Discv5.NodeAdd.RISCV64
