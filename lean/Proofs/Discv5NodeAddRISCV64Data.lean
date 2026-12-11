import Proofs.Discv5NodeAddRISCV64Register
import Proofs.Discv5SetEndpointRISCV64DataStep

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SetEndpoint.RISCV64 (decodeGPR read_gpr_known decodeGPR_put_pc assignGPR assignGPR_nextPC load_word_result load_byte_result word_vmem_from_RAM)
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

theorem mapped_word_load {p : Placement} {initial s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p initial base enr) (stable : Stable p initial s) (src : regidx)
    (origin : Address) (imm : BitVec 12) (known : decodeGPR s src = some origin)
    (width : ∀ i < 8, Readable p initial (origin + imm.signExtend 64 + BitVec.ofNat 64 i))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    let addr := origin + imm.signExtend 64
    (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) addr 8)) s := by
  let addr := origin + imm.signExtend 64
  have hit : Readable p initial addr := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using width 0 (by decide)
  have ram := (entry.platform.readRAM s stable addr 8 (.inr (.inr rfl)) width aligned).ordinary
  obtain ⟨status,mode,atStatus,mprv,translation⟩ := entry.platform.dataProfile s stable
  have user := (stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := word_vmem_from_RAM status mode atStatus mprv user translation ram aligned
  have address : (get_transformed_data_addr src (imm.signExtend 64) (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s := by
    simp only [get_transformed_data_addr,ext_data_get_addr,run_bind,run_pure,read_gpr_known _ _ _ known,
      run_map,entry.platform.addressUnmasked s stable addr hit,addr]
  simp only [EStateM.run] at address low
  simp [vmem_read,SailME.run,PreSailME.run,ExceptT.run,ExceptT.mk,ExceptT.bind,ExceptT.bindCont,
    ExceptT.pure,ExceptT.lift,liftM,MonadLiftT.monadLift,MonadLift.monadLift,Functor.map,EStateM.map,
    EStateM.run,bind,EStateM.bind,pure,EStateM.pure,address,low,addr]

theorem load_dword {p : Placement} {initial s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (origin : Address)
    (op : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (known : decodeGPR s src = some origin)
    (span : SpanOf (Readable p initial) (origin + imm.signExtend 64) 8)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    let value := mappedBytes (view p s) (origin + imm.signExtend 64) 8
    NativeStep base s (observed s (sitePC base i) (siteAt i)) (registerStep base i s dst value) := by
  let ready := put s .nextPC (fallPC base i)
  let value := mappedBytes (view p s) (origin + imm.signExtend 64) 8
  have read := mapped_word_load entry (frame.put .nextPC (fallPC base i) rfl).1 src origin imm
    ((decodeGPR_put_pc _ _ _).trans known) span aligned
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (assignGPR ready dst value) := by
    rw [op]
    change (execute_LOAD imm src dst false 8).run ready = _
    exact load_word_result imm src dst value read
  exact retire_at i entry frame atPC effect ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

theorem mapped_byte_load {p : Placement} {initial s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p initial base enr) (stable : Stable p initial s) (src : regidx)
    (origin : Address) (imm : BitVec 12) (known : decodeGPR s src = some origin)
    (span : SpanOf (Readable p initial) (origin + imm.signExtend 64) 1) :
    let addr := origin + imm.signExtend 64
    (vmem_read src (imm.signExtend 64) 1 (.Load .Data) false false false).run s =
      .ok (.Ok ((view p s).byteAt addr)) s := by
  let addr := origin + imm.signExtend 64
  have hit : Readable p initial addr := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using span 0 (by decide)
  have ram := (entry.platform.readRAM s stable addr 1 (.inl rfl) span (Nat.mod_one _)).ordinary
  obtain ⟨status,mode,atStatus,mprv,translation⟩ := entry.platform.dataProfile s stable
  have user := (stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := byte_vmem_from_RAM status mode atStatus mprv user translation ram
  have address : (get_transformed_data_addr src (imm.signExtend 64) (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s := by
    simp only [get_transformed_data_addr,ext_data_get_addr,run_bind,run_pure,read_gpr_known _ _ _ known,
      run_map,entry.platform.addressUnmasked s stable addr hit,addr]
  simp only [EStateM.run] at address low
  simp [vmem_read,SailME.run,PreSailME.run,ExceptT.run,ExceptT.mk,ExceptT.bind,ExceptT.bindCont,
    ExceptT.pure,ExceptT.lift,liftM,MonadLiftT.monadLift,MonadLift.monadLift,Functor.map,EStateM.map,
    EStateM.run,bind,EStateM.bind,pure,EStateM.pure,address,low,addr]

theorem load_unsigned_byte {p : Placement} {initial s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (i : SiteIndex) (atPC : s.regs.get? .PC = some (sitePC base i))
    (src dst : regidx) (imm : BitVec 12) (origin : Address)
    (op : (siteAt i).scalar = .LOAD (imm, src, dst, true, 1))
    (known : decodeGPR s src = some origin)
    (span : SpanOf (Readable p initial) (origin + imm.signExtend 64) 1) :
    let value := (view p s).byteAt (origin + imm.signExtend 64)
    NativeStep base s (observed s (sitePC base i) (siteAt i)) (registerStep base i s dst (value.zeroExtend 64)) := by
  let ready := put s .nextPC (fallPC base i)
  let value := (view p s).byteAt (origin + imm.signExtend 64)
  have read := mapped_byte_load entry (frame.put .nextPC (fallPC base i) rfl).1 src origin imm
    ((decodeGPR_put_pc _ _ _).trans known) span
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt i).scalar).run ready =
      .ok (.Retire_Success ()) (assignGPR ready dst (value.zeroExtend 64)) := by
    rw [op]
    change (execute_LOAD imm src dst true 1).run ready = _
    exact load_byte_result imm src dst value read
  exact retire_at i entry frame atPC effect ((assignGPR_nextPC _ _ _).trans (read_put _ _ _))

end Discv5.NodeAdd.RISCV64
