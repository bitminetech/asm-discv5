import Proofs.Discv5NodeAddRISCV64Fetch
import Proofs.Discv5NodeAddRISCV64Decode
import Proofs.Discv5SetEndpointRISCV64Execute

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement add_immediate)
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

theorem Frame.refl (p : Placement) (s : Machine) : Frame p s s :=
  ⟨⟨Kept.refl s, .refl _ _⟩, fun _ _ => rfl⟩

theorem Frame.put {p : Placement} {s t : Machine} (frame : Frame p s t)
    (r : Register) (value : RegisterType r)
    (canWrite : volatile r = true) :
    Frame p s (put t r value) := by
  refine ⟨⟨Kept.trans frame.1.1 ⟨?_,rfl,rfl,rfl,rfl⟩,frame.1.2⟩,frame.2⟩
  intro other unchanged
  apply read_put_other
  intro equal
  subst other
  simp [canWrite] at unchanged

def fallPC (base : Address) (i : SiteIndex) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

theorem listed (i : SiteIndex) : siteAt i ∈ sites := List.getElem_mem i.isLt

theorem retire_at {p : Placement} {initial s updated : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (i : SiteIndex)
    (entry : Entry p initial base enr) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (sitePC base i))
    (effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run
      (put s .nextPC (fallPC base i)) = .ok (.Retire_Success ()) updated)
    {resume : Address} (next : updated.regs.get? .nextPC = some resume) :
    NativeStep base s (observed s (sitePC base i) (siteAt i)) (put updated .PC resume) := by
  obtain ⟨comp,pads⟩ := entry.platform.profile s frame.1.1
  have native : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s =
      .ok true (put updated .PC resume) := by
    have get_pc : (get_arch_pc ()).run s = .ok (sitePC base i) s := run_read s .PC _ pc
    unfold fallPC at effect
    simp only [retireDecoded, run_bind, get_pc, run_next_pc, scalar_of_site (listed i),
      effect, run_tick _ _ next, run_pure]
  exact .caller _ (listed i) pc (actual_fetch entry frame i pc) (decoded s comp pads (listed i)) native

def allocated (s : Machine) (base : Address) : Machine :=
  put (put (put s .nextPC (base + 2#64)) .x2 (localStack s).base) .PC (base + 2#64)

theorem allocated_frame {p : Placement} {s : Machine} {base : Address} :
    Frame p s (allocated s base) :=
  (((Frame.refl p s).put .nextPC _ rfl).put .x2 _ rfl).put .PC _ rfl

private def firstSite : SiteIndex := ⟨0, by decide⟩

theorem allocate {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    NativeStep base s (observed s (sitePC base firstSite) (siteAt firstSite)) (allocated s base) := by
  let next := put s .nextPC (base + 2#64)
  have read : (rX_bits (.Regidx 2)).run next = .ok (stackPointer s) next := by
    have sp := (read_put_other s .nextPC .x2 (base + 2#64) (by decide)).trans entry.stackReg
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 _ sp]
  have address : stackPointer s + ((-144 : BitVec 12).signExtend 64) = (localStack s).base := by
    change stackPointer s + -144#64 = stackPointer s - 144#64
    bv_omega
  have update : (wX_bits (.Regidx 2) (stackPointer s + ((-144 : BitVec 12).signExtend 64))).run next =
      .ok () (put next .x2 (localStack s).base) := by rw [address]; rfl
  have pc : s.regs.get? .PC = some (sitePC base firstSite) := by
    change s.regs.get? .PC = some (base + 0#64)
    simpa using entry.pc
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt firstSite).scalar).run
      (put s .nextPC (fallPC base firstSite)) = .ok (.Retire_Success ()) (put next .x2 (localStack s).base) := by
    change (execute_ITYPE (-144) (.Regidx 2) (.Regidx 2) .ADDI).run
      (put s .nextPC (base + 0#64 + 2#64)) = _
    rw [BitVec.add_zero]
    exact add_immediate (-144) (.Regidx 2) (.Regidx 2) (stackPointer s) read update
  exact retire_at firstSite entry (.refl p s) pc effect
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

end Discv5.NodeAdd.RISCV64
