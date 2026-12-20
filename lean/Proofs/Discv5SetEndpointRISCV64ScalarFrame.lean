import Proofs.Discv5SetEndpointRISCV64DataPeer

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_outside)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem Frame.assign {p : Placement} {initial s : Machine} (frame : Frame p initial s)
    (idx : regidx) (value : Address) (allow : regNumber idx ≠ 3 ∧ regNumber idx ≠ 4) :
    Frame p initial (assignGPR s idx value) := by
  cases idx with
  | Regidx n =>
    split_gpr n <;> simp [assignGPR,regNumber,numberedReg] at allow ⊢ <;>
      first | exact frame | exact frame.put _ _ rfl

theorem Frame.patchByte {p : Placement} {initial s : Machine} {base addr : Address}
    (entry : Entry p initial base) (frame : Frame p initial s) (grant : Writable initial addr)
    (value : BitVec 8) : Frame p initial (patchRAM s (p.physical addr) value) := by
  refine ⟨patch_stable frame.stable (entry.platform.writeGrant addr grant).2,?_,frame.present⟩
  intro peer outside
  have apart : p.physical addr ≠ peer := fun eq => outside ⟨addr,grant,eq.symm⟩
  rw [patchRAM_outside s (p.physical addr) value peer.toNat (fun h => apart (BitVec.eq_of_toNat_eq h).symm)]
  exact frame.outside peer outside

theorem assignGPR_other {s : Machine} {idx : regidx} {value : Address} {r : Register}
    (other : r ≠ numberedReg (regNumber idx)) :
    (assignGPR s idx value).regs.get? r = s.regs.get? r := by
  cases idx with
  | Regidx n =>
    split_gpr n <;> simp [assignGPR,regNumber,numberedReg] at other ⊢ <;>
      exact read_put_other _ _ _ _ other

end Discv5.SetEndpoint.RISCV64
