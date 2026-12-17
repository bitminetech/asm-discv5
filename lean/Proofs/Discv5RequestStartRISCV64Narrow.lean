import Proofs.Discv5ShellSockaddrRISCV64LinuxHalfStore
import Proofs.Discv5RequestStartRISCV64Tag

namespace Discv5.RequestStart.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite writeRAM virtualWrite4)
open Discv5.ShellSockaddr.RISCV64.Linux (virtualWrite2)
open Discv5.SetEndpoint.RISCV64 (read_gpr_known mapped_store_byte decodeGPR_put_pc)
open Discv5.StoreBE.RISCV64 (patchRAM)

private theorem write_mapped {s : Machine} {physical : Address}
    (reg : regidx) (origin : Address) (known : decodeGPR s reg = some origin)
    (off : Address) (width : Nat) (valid : width = 2 ∨ width = 4)
    (alignment : (origin + off).toNat % width = 0) (ram : OrdinaryWrite s (origin + off) physical width)
    (bytes : BitVec (8 * width)) :
    (vmem_write reg off width bytes (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s physical width bytes) := by
  have source : (get_transformed_data_addr reg off (.Store .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (origin + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read_gpr_known _ _ _ known,
      ram.unmasked]
  have nativeWrite : (vmem_write_addr (.Virtaddr (origin + off)) width bytes (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s physical width bytes) := by
    rcases valid with rfl | rfl
    · exact virtualWrite2 ram alignment bytes
    · exact virtualWrite4 ram alignment bytes
  simp only [EStateM.run] at source nativeWrite
  simp [vmem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, nativeWrite]

def stored8 (p : Placement) (base : Address) (i : SiteIndex) (s : Machine) (addr value : Address) :=
  put (patchRAM (put s .nextPC (fallPC base i)) (p.physical addr) (value.setWidth 8)) .PC (fallPC base i)

theorem store8 {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src : regidx) (imm : BitVec 12) (slot value : Address)
    (op : (siteAt i).scalar = .STORE (imm, src, .Regidx 21, 1))
    (based : s.regs.get? .x21 = some slot) (loaded : decodeGPR s src = some value)
    (grant : OrdinaryWrite (put s .nextPC (fallPC base i)) (slot + imm.signExtend 64)
      (p.physical (slot + imm.signExtend 64)) 1) :
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)]
      (stored8 p base i s (slot + imm.signExtend 64) value) := by
  let ready := put s .nextPC (fallPC base i)
  let patched := patchRAM ready (p.physical (slot + imm.signExtend 64)) (value.setWidth 8)
  have loc : decodeGPR ready (.Regidx 21) = some slot := (decodeGPR_put_pc _ _ _).trans based
  have data : decodeGPR ready src = some value := (decodeGPR_put_pc _ _ _).trans loaded
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) patched := by
    rw [op]
    change (execute_STORE imm src (.Regidx 21) 1).run ready = _
    exact mapped_store_byte src (.Regidx 21) imm (Discv5.NodeAdd.RISCV64.byte_write grant) loc data rfl
  have next : patched.regs.get? .nextPC = some (fallPC base i) := read_put _ _ _
  exact retire_at entry i atPC effect next

def stored16 (p : Placement) (base : Address) (i : SiteIndex) (s : Machine) (addr value : Address) :=
  put (writeRAM (put s .nextPC (fallPC base i)) (p.physical addr) 2 (value.setWidth 16)) .PC (fallPC base i)

theorem store16 {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src : regidx) (imm : BitVec 12) (slot value : Address)
    (op : (siteAt i).scalar = .STORE (imm, src, .Regidx 21, 2))
    (based : s.regs.get? .x21 = some slot) (loaded : decodeGPR s src = some value)
    (grant : OrdinaryWrite (put s .nextPC (fallPC base i)) (slot + imm.signExtend 64)
      (p.physical (slot + imm.signExtend 64)) 2)
    (aligned : (slot + imm.signExtend 64).toNat % 2 = 0) :
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)]
      (stored16 p base i s (slot + imm.signExtend 64) value) := by
  let ready := put s .nextPC (fallPC base i)
  let patched := writeRAM ready (p.physical (slot + imm.signExtend 64)) 2 (value.setWidth 16)
  have loc : decodeGPR ready (.Regidx 21) = some slot := (decodeGPR_put_pc _ _ _).trans based
  have data : decodeGPR ready src = some value := (decodeGPR_put_pc _ _ _).trans loaded
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) patched := by
    rw [op]
    change (execute_STORE imm src (.Regidx 21) 2).run ready = _
    have writes := write_mapped (.Regidx 21) slot loc (imm.signExtend 64) 2
      (.inl rfl) aligned grant (value.setWidth 16)
    have assertion : ((LeanRV64D.assert (2 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run ready = .ok () ready := rfl
    have low : (Sail.BitVec.extractLsb value ((Int.ofNat (2 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 2) =
        value.setWidth 16 := by
      change (value.extractLsb' 0 16).setWidth 16 = _
      rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp only [execute_STORE,run_bind,run_pure,assertion,
      read_gpr_known _ _ _ data,show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
    erw [low,writes]
    rfl
  have next : patched.regs.get? .nextPC = some (fallPC base i) := read_put _ _ _
  exact retire_at entry i atPC effect next

def stored32 (p : Placement) (base : Address) (i : SiteIndex) (s : Machine) (addr value : Address) :=
  put (writeRAM (put s .nextPC (fallPC base i)) (p.physical addr) 4 (value.setWidth 32)) .PC (fallPC base i)

theorem store32 {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src : regidx) (imm : BitVec 12) (slot value : Address)
    (op : (siteAt i).scalar = .STORE (imm, src, .Regidx 21, 4))
    (based : s.regs.get? .x21 = some slot) (loaded : decodeGPR s src = some value)
    (grant : OrdinaryWrite (put s .nextPC (fallPC base i)) (slot + imm.signExtend 64)
      (p.physical (slot + imm.signExtend 64)) 4)
    (aligned : (slot + imm.signExtend 64).toNat % 4 = 0) :
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)]
      (stored32 p base i s (slot + imm.signExtend 64) value) := by
  let ready := put s .nextPC (fallPC base i)
  let patched := writeRAM ready (p.physical (slot + imm.signExtend 64)) 4 (value.setWidth 32)
  have loc : decodeGPR ready (.Regidx 21) = some slot := (decodeGPR_put_pc _ _ _).trans based
  have data : decodeGPR ready src = some value := (decodeGPR_put_pc _ _ _).trans loaded
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) patched := by
    rw [op]
    change (execute_STORE imm src (.Regidx 21) 4).run ready = _
    have writes := write_mapped (.Regidx 21) slot loc (imm.signExtend 64) 4
      (.inr rfl) aligned grant (value.setWidth 32)
    have assertion : ((LeanRV64D.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run ready = .ok () ready := rfl
    have low : (Sail.BitVec.extractLsb value ((Int.ofNat (4 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 4) =
        value.setWidth 32 := by
      change (value.extractLsb' 0 32).setWidth 32 = _
      rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp only [execute_STORE,run_bind,run_pure,assertion,
      read_gpr_known _ _ _ data,show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
    erw [low,writes]
    rfl
  have next : patched.regs.get? .nextPC = some (fallPC base i) := read_put _ _ _
  exact retire_at entry i atPC effect next

end Discv5.RequestStart.RISCV64
