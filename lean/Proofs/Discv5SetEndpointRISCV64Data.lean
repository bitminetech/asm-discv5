import Proofs.Discv5SetEndpointRISCV64Scalar
import Proofs.Discv5SetEndpointRISCV64RAM
import Proofs.RISCV64LinkedFetch
import Proofs.RISCV64LinuxRAMData

namespace Discv5.SetEndpoint.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord word_regs virtualWordWrite)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem read_word {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (src : Gpr) (origin : Address) (imm : BitVec 12) (known : src.read s = some origin)
    (width : ∀ i < 8, Readable initial base (origin + imm.signExtend 64 + BitVec.ofNat 64 i))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    let addr := origin + imm.signExtend 64
    (vmem_read (.Regidx src.number) (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) addr 8)) s := by
  let addr := origin + imm.signExtend 64
  have hit : Readable initial base addr := by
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
    (width : ∀ k < 8, Readable initial base (origin + imm.signExtend 64 + BitVec.ofNat 64 k))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (opcode : (siteAt i).scalar = .LOAD (imm, .Regidx src.number, .Regidx dst.number, false, 8))
    (following : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let value := mappedBytes (view p s) (origin + imm.signExtend 64) 8
    let t := writeAdvance base i s dst value (sitePC base j)
    Replay p base (link initial) s [.caller (observation s base i)] t ∧ Cursor p initial base j t := by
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


end Discv5.SetEndpoint.RISCV64
