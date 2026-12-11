import Proofs.Discv5SetEndpointRISCV64RegisterStep
import Proofs.Discv5SetEndpointRISCV64Patch
import Proofs.Discv5NodeRemoveRISCV64Store

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord virtualWordWrite OrdinaryWordWrite)
open Discv5.StoreBE.RISCV64 (patchRAM virtualByteWrite OrdinaryByteWrite patchRAM_commute)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem mapped_word_load {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (stable : Stable p initial s) (src : regidx)
    (origin : Address) (imm : BitVec 12) (known : decodeGPR s src = some origin)
    (width : ∀ i < 8, Readable initial base (origin + imm.signExtend 64 + BitVec.ofNat 64 i))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    let addr := origin + imm.signExtend 64
    (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) addr 8)) s := by
  let addr := origin + imm.signExtend 64
  have hit : Readable initial base addr := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using width 0 (by decide)
  have ram := (entry.platform.readWord s stable addr width aligned).ordinary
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

theorem mapped_byte_load {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (stable : Stable p initial s) (src : regidx)
    (origin : Address) (imm : BitVec 12) (known : decodeGPR s src = some origin)
    (allowed : Readable initial base (origin + imm.signExtend 64)) :
    (vmem_read src (imm.signExtend 64) 1 (.Load .Data) false false false).run s =
      .ok (.Ok ((view p s).byteAt (origin + imm.signExtend 64))) s := by
  let addr := origin + imm.signExtend 64
  have ram := (entry.platform.readByte s stable addr allowed).ordinary
  obtain ⟨status,mode,atStatus,mprv,translation⟩ := entry.platform.dataProfile s stable
  have user := (stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := byte_vmem_from_RAM status mode atStatus mprv user translation ram
  have address : (get_transformed_data_addr src (imm.signExtend 64) (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s := by
    simp only [get_transformed_data_addr,ext_data_get_addr,run_bind,run_pure,read_gpr_known _ _ _ known,
      run_map,entry.platform.addressUnmasked s stable addr allowed,addr]
  simp only [EStateM.run] at address low
  simp [vmem_read,SailME.run,PreSailME.run,ExceptT.run,ExceptT.mk,ExceptT.bind,ExceptT.bindCont,
    ExceptT.pure,ExceptT.lift,liftM,MonadLiftT.monadLift,MonadLift.monadLift,Functor.map,EStateM.map,
    EStateM.run,bind,EStateM.bind,pure,EStateM.pure,address,low,addr]

theorem load_word_result {s : Machine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (grant : (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok value) s) :
    (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) (assignGPR s dst value) := by
  have checkWidth : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD,run_bind,show sign_extend (m:=64) imm = imm.signExtend 64 from rfl]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind,RETIRE_SUCCESS]
  erw [show extend_value false value = value from BitVec.signExtend_eq value,assignGPR_run]
  rfl

theorem load_byte_result {s : Machine} (imm : BitVec 12) (src dst : regidx) (value : BitVec 8)
    (grant : (vmem_read src (imm.signExtend 64) 1 (.Load .Data) false false false).run s =
      .ok (.Ok value) s) :
    (execute_LOAD imm src dst true 1).run s = .ok (.Retire_Success ()) (assignGPR s dst (value.zeroExtend 64)) := by
  have checkWidth : ((LeanRV64D.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD,run_bind,show sign_extend (m:=64) imm = imm.signExtend 64 from rfl]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind,RETIRE_SUCCESS]
  erw [show extend_value true value = value.zeroExtend 64 from rfl,assignGPR_run]
  rfl

theorem store_word_result {s : Machine} {address physical origin value : Address}
    (src dst : regidx) (imm : BitVec 12)
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (based : decodeGPR s dst = some origin) (loaded : decodeGPR s src = some value)
    (exactAddress : origin + imm.signExtend 64 = address) :
    (execute_STORE imm src dst 8).run s = .ok (.Retire_Success ()) (patchWord s physical value) := by
  have read := read_gpr_known _ _ _ based
  have word := read_gpr_known _ _ _ loaded
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned value
  have write : (vmem_write dst (imm.signExtend 64) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical value) := by
    simp only [EStateM.run] at read unmasked writes
    simp [vmem_write,get_transformed_data_addr,ext_data_get_addr,read,unmasked,writes,exactAddress,
      SailME.run,PreSailME.run,ExceptT.run,ExceptT.mk,ExceptT.bind,ExceptT.bindCont,
      ExceptT.pure,ExceptT.lift,liftM,MonadLiftT.monadLift,MonadLift.monadLift,
      Functor.map,EStateM.map,EStateM.run,bind,EStateM.bind,pure,EStateM.pure]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have bits : (Sail.BitVec.extractLsb value 63 0).setWidth 64 = value := by
    change (value.extractLsb' 0 64).setWidth 64 = _
    rw [BitVec.setWidth_eq,BitVec.extractLsb'_eq_self]
  simp only [execute_STORE,run_bind,run_pure,width,word]
  erw [bits,show sign_extend (m:=64) imm = imm.signExtend 64 from rfl,write]
  rfl

theorem mapped_store_byte {s : Machine} {address physical origin value : Address}
    (src dst : regidx) (imm : BitVec 12) (ram : OrdinaryByteWrite s address physical)
    (based : decodeGPR s dst = some origin) (loaded : decodeGPR s src = some value)
    (exactAddress : origin + imm.signExtend 64 = address) :
    (execute_STORE imm src dst 1).run s = .ok (.Retire_Success ()) (patchRAM s physical (value.setWidth 8)) := by
  have writes := Discv5.Model.NodeRemove.RISCV64.write_byte_from_register ram dst origin
    (imm.signExtend 64) (read_gpr_known _ _ _ based) exactAddress (value.setWidth 8)
  exact Discv5.Model.NodeRemove.RISCV64.run_storeByte src dst imm value (read_gpr_known _ _ _ loaded) writes

theorem missing_data_read {s : Machine} (src : regidx) (offset : Address) (width : Nat)
    (missing : decodeGPR s src = none) :
    (vmem_read src offset width (.Load .Data) false false false).run s = .error .Unreachable s := by
  have failure := read_gpr_missing s src missing
  simp only [EStateM.run] at failure
  simp [vmem_read,get_transformed_data_addr,ext_data_get_addr,failure,SailME.run,PreSailME.run,
    ExceptT.run,ExceptT.mk,ExceptT.bind,ExceptT.bindCont,ExceptT.pure,ExceptT.lift,liftM,
    MonadLiftT.monadLift,MonadLift.monadLift,Functor.map,EStateM.map,EStateM.run,bind,EStateM.bind]

theorem missing_data_base_write {s : Machine} (dst : regidx) (offset : Address) (width : Nat)
    (data : BitVec (8 * width)) (missing : decodeGPR s dst = none) :
    (vmem_write dst offset width data (.Store .Data) false false false).run s = .error .Unreachable s := by
  have failure := read_gpr_missing s dst missing
  simp only [EStateM.run] at failure
  simp [vmem_write,get_transformed_data_addr,ext_data_get_addr,failure,SailME.run,PreSailME.run,
    ExceptT.run,ExceptT.mk,ExceptT.bind,ExceptT.bindCont,ExceptT.pure,ExceptT.lift,liftM,
    MonadLiftT.monadLift,MonadLift.monadLift,Functor.map,EStateM.map,EStateM.run,bind,EStateM.bind]

theorem load_base_present {width : Nat} {s t : Machine} (src dst : regidx) (imm : BitVec 12)
    (sign : Bool) (supported : width = 1 ∨ width = 8)
    (effect : (execute_LOAD imm src dst sign width).run s = .ok (.Retire_Success ()) t) :
    ∃ v, decodeGPR s src = some v := by
  cases h : decodeGPR s src with
  | some v => exact ⟨v,rfl⟩
  | none =>
    have checkWidth : ((LeanRV64D.assert (width ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := by
      rcases supported with rfl | rfl <;> rfl
    simp only [execute_LOAD,run_bind] at effect
    erw [checkWidth] at effect
    dsimp only at effect
    erw [missing_data_read src _ _ h] at effect
    contradiction

theorem store_registers_present {width : Nat} {s t : Machine} (src dst : regidx) (imm : BitVec 12)
    (supported : width = 1 ∨ width = 8)
    (effect : (execute_STORE imm src dst width).run s = .ok (.Retire_Success ()) t) :
    ∃ origin value, decodeGPR s dst = some origin ∧ decodeGPR s src = some value := by
  have checkWidth (width : Nat) (fit : width = 1 ∨ width = 8) :
      ((PreSail.assert (width ≤b LeanRV64D.Functions.xlen_bytes)
          "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := by
    rcases fit with rfl | rfl <;> rfl
  cases h : decodeGPR s src with
  | none =>
    simp [execute_STORE,run_bind,run_map,run_pure,checkWidth width supported,read_gpr_missing _ _ h] at effect
  | some v =>
    cases hd : decodeGPR s dst with
    | some d => exact ⟨d,v,rfl,rfl⟩
    | none =>
      simp [execute_STORE,run_bind,run_map,run_pure,checkWidth width supported,read_gpr_known _ _ _ h,
        missing_data_base_write _ _ _ _ hd] at effect

theorem patchWord_commutes (s : Machine) (dst peer value : Address) (byte : BitVec 8)
    (away : ∀ i < 8, peer ≠ dst + BitVec.ofNat 64 i) :
    patchWord (patchRAM s peer byte) dst value = patchRAM (patchWord s dst value) peer byte := by
  unfold patchWord
  generalize h : List.range 8 = indices
  have fits : ∀ i ∈ indices, i < 8 := fun i mem => List.mem_range.mp (h ▸ mem)
  clear h
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons]
    rw [patchRAM_commute _ _ _ _ _ (away i (fits i List.mem_cons_self))]
    exact ih _ (fun j mem => fits j (List.mem_cons_of_mem _ mem))

theorem mapped_bytes_congr (left right : LinuxMapping) (address : Address) (n : Nat)
    (same : ∀ i < n, left.byteAt (address + BitVec.ofNat 64 i) = right.byteAt (address + BitVec.ofNat 64 i)) :
    mappedBytes left address n = mappedBytes right address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    have head : left.byteAt address = right.byteAt address := by
      simpa using same 0 (by omega)
    cases n with
    | zero => exact head
    | succ n =>
      have rest := ih (address + 1#64) (fun i fit => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact same (1 + i) (by omega))
      simp only [mappedBytes,head,rest]

theorem mapped_word_patch {p : Placement} {initial current : Machine} {base peer address : Address}
    {byte : BitVec 8} (outside : PeerOutside p initial base peer)
    (within : ∀ i < 8, Readable initial base (address + BitVec.ofNat 64 i)) :
    mappedBytes (view p (patchRAM current peer byte)) address 8 =
      mappedBytes (view p current) address 8 := by
  apply mapped_bytes_congr
  intro i fit
  exact patch_protected_byte outside (.inr (.inl (within i fit)))

end Discv5.SetEndpoint.RISCV64
