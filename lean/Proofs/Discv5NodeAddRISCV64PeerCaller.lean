import Proofs.Discv5NodeAddRISCV64PeerData

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem caller_step_patch {p : Placement} {s t updated : Machine} {base peer resume : Address}
    {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (frame : Frame p s t) (outside : PeerOutside p s base peer)
    (i : SiteIndex) (byte : BitVec 8) (pc : t.regs.get? .PC = some (sitePC base i))
    (executed : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run
      (patch (put t .nextPC (fallPC base i)) peer byte) = .ok (.Retire_Success ()) (patch updated peer byte))
    (next : updated.regs.get? .nextPC = some resume) :
    NativeStep base (patch t peer byte) (observed t (sitePC base i) (siteAt i))
      (patch (put updated .PC resume) peer byte) := by
  let u := patch t peer byte
  have stable := patch_stable frame.1 outside.1 byte
  obtain ⟨comp,pads⟩ := entry.platform.profile u stable.1
  have native : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run u =
      .ok true (patch (put updated .PC resume) peer byte) := by
    have archPC : (get_arch_pc ()).run u = .ok (sitePC base i) u := run_read u .PC (sitePC base i) pc
    have patchedEffect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run
        (put u .nextPC (fallPC base i)) = .ok (.Retire_Success ()) (patch updated peer byte) := executed
    have nextPC : (patch updated peer byte).regs.get? .nextPC = some resume := next
    unfold fallPC at patchedEffect
    simp only [retireDecoded,run_bind,archPC,run_next_pc,scalar_of_site (listed i),
      patchedEffect,run_tick _ _ nextPC,run_pure]
    rfl
  have step : NativeStep base u (observed u (sitePC base i) (siteAt i))
      (patch (put updated .PC resume) peer byte) :=
    .caller _ (listed i) pc (caller_fetch_patch entry frame outside i pc) (decoded u comp pads (listed i)) native
  rw [observed_same_registers (s := u) (t := t) rfl] at step
  exact step

end Discv5.NodeAdd.RISCV64
