import Proofs.Discv5EntrySetRISCV64Scalar
import Proofs.Discv5IPLANRISCV64RAM
import Proofs.RISCV64LinkedFetch
import Proofs.RISCV64LinuxRAMData
import Proofs.Discv5NodeRemoveRISCV64Store
import Proofs.Discv5StoreBERISCV64Contract

namespace Discv5.EntrySet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord word_regs virtualWordWrite)
open Discv5.CandidateFind.RISCV64 (executeScalar)
open Discv5.IPLAN.RISCV64 (word_vmem_from_RAM)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem read_word {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (src : Gpr) (origin : Address) (imm : BitVec 12) (known : src.read s = some origin)
    (width : ∀ i < 8, Readable initial (origin + imm.signExtend 64 + BitVec.ofNat 64 i))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    let addr := origin + imm.signExtend 64
    (vmem_read (.Regidx src.number) (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) addr 8)) s := by
  let addr := origin + imm.signExtend 64
  have hit : Readable initial addr := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using width 0 (by decide)
  have ram := (entry.platform.readWord s frame.stable addr width aligned).ordinary
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile s frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := word_vmem_from_RAM status mode atStatus mprv user translation ram aligned
  have address : (get_transformed_data_addr (.Regidx src.number) (imm.signExtend 64) (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, src.run_read s _ known,
      run_map, entry.platform.addressUnmasked s frame.stable addr hit, addr]
  simp only [EStateM.run] at address low
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, address, low, addr]

private theorem execute_word_load {s t : Machine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (grant : (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok value) s)
    (written : (wX_bits dst value).run s = .ok () t) :
    (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) t := by
  have checkWidth : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, show sign_extend (m:=64) imm = imm.signExtend 64 from rfl]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind, RETIRE_SUCCESS]
  erw [show extend_value false value = value from BitVec.signExtend_eq value, written]
  rfl

theorem Cursor.loadAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (src dst : Gpr)
    (origin : Address) (imm : BitVec 12) (known : src.read (prepared base i s) = some origin)
    (width : ∀ k < 8, Readable initial (origin + imm.signExtend 64 + BitVec.ofNat 64 k))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (opcode : (siteAt i).scalar = .LOAD (imm, .Regidx src.number, .Regidx dst.number, false, 8))
    (following : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let value := mappedBytes (view p s) (origin + imm.signExtend 64) 8
    let t := writeAdvance base i s dst value (sitePC base j)
    Replay base (link initial) s [observation s base i] t ∧ Cursor p initial base j t := by
  refine c.writeAt entry dst _ ?_ following
  let u := prepared base i s
  have ready := c.frame.put .nextPC (fallPC base i) rfl
  have access := read_word entry ready src origin imm known width aligned
  have bytes : mappedBytes (view p u) (origin + imm.signExtend 64) 8 =
      mappedBytes (view p s) (origin + imm.signExtend 64) 8 := rfl
  rw [opcode]
  change (execute_LOAD imm (.Regidx src.number) (.Regidx dst.number) false 8).run u = _
  apply execute_word_load imm _ _ (mappedBytes (view p s) (origin + imm.signExtend 64) 8)
  · rw [← bytes]
    exact access
  · exact dst.run_write _ _

private theorem read_byte {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (src : Gpr) (origin : Address) (imm : BitVec 12) (known : src.read s = some origin)
    (allowed : Readable initial (origin + imm.signExtend 64)) :
    (vmem_read (.Regidx src.number) (imm.signExtend 64) 1 (.Load .Data) false false false).run s =
      .ok (.Ok ((view p s).byteAt (origin + imm.signExtend 64))) s := by
  let addr := origin + imm.signExtend 64
  have ram := (entry.platform.readByte s frame.stable addr allowed).ordinary
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile s frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := byte_vmem_from_RAM status mode atStatus mprv user translation ram
  have address : (get_transformed_data_addr (.Regidx src.number) (imm.signExtend 64) (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, src.run_read s _ known,
      run_map, entry.platform.addressUnmasked s frame.stable addr allowed, addr]
  simp only [EStateM.run] at address low
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, address, low, addr]

private theorem execute_byte_load {s t : Machine} (imm : BitVec 12) (src dst : regidx) (value : BitVec 8)
    (grant : (vmem_read src (imm.signExtend 64) 1 (.Load .Data) false false false).run s =
      .ok (.Ok value) s)
    (written : (wX_bits dst (value.zeroExtend 64)).run s = .ok () t) :
    (execute_LOAD imm src dst true 1).run s = .ok (.Retire_Success ()) t := by
  have checkWidth : ((LeanRV64D.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD,run_bind,show sign_extend (m:=64) imm = imm.signExtend 64 from rfl]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind,RETIRE_SUCCESS]
  erw [show extend_value true value = value.zeroExtend 64 from rfl,written]
  rfl

theorem Cursor.byteAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (src dst : Gpr)
    (origin : Address) (imm : BitVec 12) (known : src.read (prepared base i s) = some origin)
    (allowed : Readable initial (origin + imm.signExtend 64))
    (opcode : (siteAt i).scalar = .LOAD (imm, .Regidx src.number, .Regidx dst.number, true, 1))
    (following : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let value := ((view p s).byteAt (origin + imm.signExtend 64)).zeroExtend 64
    let t := writeAdvance base i s dst value (sitePC base j)
    Replay base (link initial) s [observation s base i] t ∧ Cursor p initial base j t := by
  refine c.writeAt entry dst _ ?_ following
  let u := prepared base i s
  have ready := c.frame.put .nextPC (fallPC base i) rfl
  have access := read_byte entry ready src origin imm known allowed
  rw [opcode]
  change (execute_LOAD imm (.Regidx src.number) (.Regidx dst.number) true 1).run u = _
  exact execute_byte_load imm _ _ _ access (dst.run_write _ _)

theorem Frame.patchByte {p : Placement} {s t : Machine} {base addr : Address} (data : BitVec 8)
    (entry : Entry p s base) (frame : Frame p s t) (owned : Writable s addr) :
    Frame p s (Discv5.StoreBE.RISCV64.patchRAM t (p.physical addr) data) := by
  have ram : RAMFrame p.ordinary t (Discv5.StoreBE.RISCV64.patchRAM t (p.physical addr) data) :=
    RAMFrame.insert (entry.platform.writeGrant _ owned).2 data
  have unchanged : Kept t (Discv5.StoreBE.RISCV64.patchRAM t (p.physical addr) data) :=
    ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨frame.stable.1.trans unchanged, frame.stable.2.trans ram⟩, ?_, frame.present⟩
  intro phys outside
  have ne : phys ≠ p.physical addr := fun h => outside ⟨addr, owned, h⟩
  have atNat : phys.toNat ≠ (p.physical addr).toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
  exact (Discv5.StoreBE.RISCV64.patchRAM_outside _ _ _ _ atNat).trans (frame.outside phys outside)

theorem Cursor.storeByteAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (src dst : Gpr)
    (origin value : Address) (imm : BitVec 12)
    (originReg : dst.read (prepared base i s) = some origin) (valueReg : src.read (prepared base i s) = some value)
    (allowed : Writable initial (origin + imm.signExtend 64))
    (opcode : (siteAt i).scalar = .STORE (imm, .Regidx src.number, .Regidx dst.number, 1))
    (following : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let mem := Discv5.StoreBE.RISCV64.patchRAM (prepared base i s)
      (p.physical (origin + imm.signExtend 64)) (value.setWidth 8)
    let t := put mem .PC (sitePC base j)
    Replay base (link initial) s [observation s base i] t ∧ Cursor p initial base j t := by
  let u := prepared base i s
  let addr := origin + imm.signExtend 64
  let mem := Discv5.StoreBE.RISCV64.patchRAM u (p.physical addr) (value.setWidth 8)
  have frame := c.frame.put .nextPC (fallPC base i) rfl
  have ram := entry.platform.writeByte u frame.stable addr allowed
  have writes := Discv5.Model.NodeRemove.RISCV64.write_byte_from_register ram (.Regidx dst.number)
    origin (imm.signExtend 64) (dst.run_read u _ originReg) rfl (value.setWidth 8)
  have effect := Discv5.Model.NodeRemove.RISCV64.run_storeByte (.Regidx src.number) (.Regidx dst.number)
    imm value (src.run_read u _ valueReg) writes
  have next : fallPC base i = sitePC base j := by
    unfold fallPC sitePC
    rw [address_offset, following]
  have nextPC : mem.regs.get? .nextPC = some (sitePC base j) :=
    (read_put _ _ _).trans (congrArg some next)
  refine ⟨retire_at i entry c.frame c.pc (opcode.symm ▸ effect) nextPC,
    (frame.patchByte (value.setWidth 8) entry allowed).put .PC _ rfl, read_put _ _ _, ?_⟩
  change (put u .PC (sitePC base j)).regs.get? .x2 = _
  rw [read_put_other _ _ _ _ (by decide)]
  exact (read_put_other _ _ _ _ (by decide)).trans c.stack

private theorem execute_store_word {s : Machine} {address physical origin value : Address}
    (src dst : Gpr) (imm : BitVec 12)
    (ram : Discv5.Bucket.RISCV64.OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (based : dst.read s = some origin) (loaded : src.read s = some value) (exactAddress : origin + imm.signExtend 64 = address) :
    (executeScalar (.STORE (imm, .Regidx src.number, .Regidx dst.number, 8))).run s =
      .ok (.Retire_Success ()) (patchWord s physical value) := by
  have read := dst.run_read s origin based
  have word := src.run_read s value loaded
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned value
  have write : (vmem_write (.Regidx dst.number) (imm.signExtend 64) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical value) := by
    simp only [EStateM.run] at read unmasked writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes, exactAddress,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have bits : (Sail.BitVec.extractLsb value 63 0).setWidth 64 = value := by
    change (value.extractLsb' 0 64).setWidth 64 = _
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  change (execute_STORE imm (.Regidx src.number) (.Regidx dst.number) 8).run s = _
  simp only [execute_STORE, run_bind, run_pure, width, word]
  erw [bits, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, write]
  rfl

theorem Cursor.storeAt {p : Placement} {initial s : Machine} {base : Address} {i j : SiteIndex}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (src dst : Gpr)
    (origin value : Address) (imm : BitVec 12)
    (originReg : dst.read (prepared base i s) = some origin) (valueReg : src.read (prepared base i s) = some value)
    (width : ∀ k < 8, Writable initial (origin + imm.signExtend 64 + BitVec.ofNat 64 k))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (opcode : (siteAt i).scalar = .STORE (imm, .Regidx src.number, .Regidx dst.number, 8))
    (following : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let mem := patchWord (prepared base i s) (p.physical (origin + imm.signExtend 64)) value
    let t := put mem .PC (sitePC base j)
    Replay base (link initial) s [observation s base i] t ∧ Cursor p initial base j t := by
  let u := prepared base i s
  let addr := origin + imm.signExtend 64
  have frame := c.frame.put .nextPC (fallPC base i) rfl
  have ram := entry.platform.writeWord u frame.stable addr width aligned
  have effect := execute_store_word src dst imm ram aligned originReg valueReg (show origin + imm.signExtend 64 = addr from rfl)
  have next : fallPC base i = sitePC base j := by
    unfold fallPC sitePC
    rw [address_offset, following]
  have nextPC : (patchWord u (p.physical addr) value).regs.get? .nextPC = some (sitePC base j) := by
    rw [word_regs]
    exact (read_put _ _ _).trans (congrArg some next)
  have patched := frame.patchWord entry value width aligned
  refine ⟨retire_at i entry c.frame c.pc (opcode.symm ▸ effect) nextPC,
    (patched.put .PC _ rfl), read_put _ _ _, ?_⟩
  rw [read_put_other _ _ _ _ (by decide), word_regs]
  exact (read_put_other _ _ _ _ (by decide)).trans c.stack

end Discv5.EntrySet.RISCV64
