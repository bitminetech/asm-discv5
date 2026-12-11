import Proofs.Discv5NodeAddRISCV64ObservedLoans
import Proofs.Discv5NodeAddRISCV64ScalarRetirement
import Proofs.Discv5NodeAddRISCV64PeerCaller

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_put_pc regNumber numberedReg aligned_add allowedDst)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

private def rootBases : List (BitVec 5) := [2,6,9,18,19,26]

private def rootSiteSupported (i : SiteIndex) : Prop :=
  ScalarSupported (siteAt i).scalar ∧
    (match dataBase (siteAt i).scalar with
     | none => True
     | some (.Regidx n) => n ∈ rootBases) ∧
    (branchOffset (siteAt i).scalar).toNat % 2 = 0 ∧ (siteAt i).offset % 2 = 0

private instance (i : SiteIndex) : Decidable (rootSiteSupported i) := by
  unfold rootSiteSupported
  cases dataBase (siteAt i).scalar with
  | none => infer_instance
  | some src => cases src; infer_instance

private theorem root_site_supported (i : SiteIndex) : rootSiteSupported i :=
  (by decide +kernel : ∀ i : SiteIndex, rootSiteSupported i) i

private theorem root_register {s : Machine} {n : BitVec 5} {v : Address}
    (member : n ∈ rootBases) (known : decodeGPR s (.Regidx n) = some v) :
    dataRegister s (.Regidx n) = v := by
  simp only [rootBases,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact congrArg (fun value : Option Address => value.getD 0) known

theorem root_scalar_retirement {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr)
    (i : SiteIndex) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (sitePC base i))
    (grant : EventGranted p initial base (observed s (sitePC base i) (siteAt i)))
    (aligned : WordEventAligned (observed s (sitePC base i) (siteAt i)))
    (retired : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t) :
    Frame p initial t ∧
    ((∀ dst, scalarDestination (siteAt i).scalar = some dst → regNumber dst ≠ 2) →
      t.regs.get? .x2 = s.regs.get? .x2) ∧
    (∀ peer byte, PeerOutside p initial base peer →
      NativeStep base (patch s peer byte) (observed s (sitePC base i) (siteAt i)) (patch t peer byte)) := by
  let before := put s .nextPC (fallPC base i)
  have actual : (retireScalar (siteAt i).encoding.width (executeScalar (siteAt i).scalar)).run s = .ok true t := by
    simpa only [retireDecoded,retireScalar,scalar_of_site (listed i)] using retired
  obtain ⟨exec,next,effect,nextReg,finish⟩ := successful_scalar_retirement pc actual
  obtain ⟨support,bases,immediate,offset⟩ := root_site_supported i
  have same src (which : dataBase (siteAt i).scalar = some src) v (known : decodeGPR before src = some v) :
      dataRegister s src = v := by
    rw [which] at bases
    cases src with
    | Regidx n => exact root_register bases ((decodeGPR_put_pc _ _ _).symm.trans known)
  have even : (sitePC base i).toNat % 2 = 0 := aligned_add (by decide) (by have h := entry.alignment; omega) (by
    rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    exact offset)
  have address : effectiveAddress s (siteAt i) = addressFrom (dataRegister s) (siteAt i).scalar := by
    unfold effectiveAddress
    generalize (siteAt i).scalar = op
    cases op <;> rfl
  have loans := observed_loans (s := before) (fun _ => address) same grant aligned
    (jump_aligned (sitePC base i) (siteAt i).scalar even immediate)
  have ready : Frame p initial before := frame.put .nextPC _ rfl
  have pcBefore : before.regs.get? .PC = some (sitePC base i) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have result := scalar_result entry ready (siteAt i).scalar support loans pcBefore (read_put _ _ _) effect
  rw [finish]
  refine ⟨result.frame.put .PC _ rfl, ?_, ?_⟩
  · intro fixed
    exact (read_put_other _ _ _ _ (by decide)).trans
      ((result.stack fixed).trans (read_put_other _ _ _ _ (by decide)))
  · intro peer byte outside
    exact caller_step_patch entry frame outside i byte pc (result.patch peer byte outside) nextReg

end Discv5.NodeAdd.RISCV64
