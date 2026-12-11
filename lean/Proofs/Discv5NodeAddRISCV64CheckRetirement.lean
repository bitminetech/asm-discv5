import Proofs.Discv5NodeAddRISCV64ScalarResult
import Proofs.Discv5NodeAddRISCV64ScalarRetirement
import Proofs.Discv5NodeAddRISCV64StackMotion

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem check_scalar_retirement {p : Placement} {initial s t : Machine} {base pc : Address}
    {enr : EthLib.Networking.Enr.Enr} {width : Nat} {op : instruction}
    (entry : Entry p initial base enr) (frame : Frame p initial s) (atPC : s.regs.get? .PC = some pc)
    (supported : ScalarSupported op)
    (loans : ScalarLoans p initial (put s .nextPC (pc + BitVec.ofNat 64 width)) pc op)
    (actual : (retireScalar width (executeScalar op)).run s = .ok true t) :
    Frame p initial t ∧
    ((∃ delta, op = .ITYPE (delta,.Regidx 2,.Regidx 2,.ADDI)) ∨
      (∀ dst, scalarDestination op = some dst → Discv5.SetEndpoint.RISCV64.regNumber dst ≠ 2) →
        ∀ sp, s.regs.get? .x2 = some sp → t.regs.get? .x2 = some (stackValue sp op)) ∧
    (∀ peer byte, PeerOutside p initial base peer →
      (retireScalar width (executeScalar op)).run (patch s peer byte) = .ok true (patch t peer byte)) := by
  let next := pc + BitVec.ofNat 64 width
  let before := put s .nextPC next
  obtain ⟨exec,target,effect,atTarget,finish⟩ := successful_scalar_retirement atPC actual
  have prepared : Frame p initial before := frame.put .nextPC _ rfl
  have atPC' : before.regs.get? .PC = some pc := (read_put_other _ _ _ _ (by decide)).trans atPC
  have result := scalar_result entry prepared op supported loans atPC' (read_put _ _ _) effect
  rw [finish]
  refine ⟨result.frame.put .PC _ rfl,?_,?_⟩
  · intro shape sp atSP
    exact (read_put_other _ _ _ _ (by decide)).trans
      (scalar_stack_motion result shape ((read_put_other _ _ _ _ (by decide)).trans atSP) effect)
  · intro peer byte outside
    have readPC : (get_arch_pc ()).run (patch s peer byte) = .ok pc (patch s peer byte) :=
      run_read _ .PC _ atPC
    have executed : (executeScalar op).run (put (patch s peer byte) .nextPC next) =
        .ok (.Retire_Success ()) (patch exec peer byte) := result.patch peer byte outside
    have resume : (patch exec peer byte).regs.get? .nextPC = some target := atTarget
    unfold next at executed
    simp only [retireScalar,run_bind,readPC,run_next_pc,executed,run_tick _ _ resume,run_pure]
    rfl

end Discv5.NodeAdd.RISCV64
