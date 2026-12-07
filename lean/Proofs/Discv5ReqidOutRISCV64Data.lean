import Proofs.Discv5ReqidOutRISCV64Scalar
import Proofs.Discv5ReqidOutRISCV64Loans
import Proofs.Discv5IPLANRISCV64RAM

namespace Discv5.ReqidOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.IPLAN.RISCV64 (word_vmem_from_RAM)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

private theorem run_data {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (src : Gpr) (origin off : Address) (known : src.read s = some origin) (width : Nat)
    (allowed : InputData p initial (origin + off))
    (ram : (vmem_read_addr (.Virtaddr (origin + off)) width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) (origin + off) width)) s) :
    (vmem_read (.Regidx src.number) off width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) (origin + off) width)) s := by
  have address : (get_transformed_data_addr (.Regidx src.number) off (.Load .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (origin + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, src.run_read s _ known,
      run_map, entry.platform.readAddress s frame.stable _ (.inl allowed)]
  simp only [EStateM.run] at address ram
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, address, ram]

private theorem execute_load {s t : Machine} (src dst : Gpr) (imm : BitVec 12) (unsigned : Bool)
    (width : Nat) (size : width = 1 ∨ width = 8) (data : BitVec (8 * width))
    (grant : (vmem_read (.Regidx src.number) (imm.signExtend 64) width (.Load .Data) false false false).run s =
      .ok (.Ok data) s)
    (written : (wX_bits (.Regidx dst.number) (extend_value unsigned data)).run s = .ok () t) :
      (executeScalar (.LOAD (imm, .Regidx src.number, .Regidx dst.number, unsigned, width))).run s =
        .ok (.Retire_Success ()) t := by
  rcases size with rfl | rfl
  all_goals
    simp only [executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
      execute_LOAD, run_bind, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
    erw [show (LeanRV64D.assert ((_ : Nat) ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s from rfl]
    dsimp only
    erw [grant]
    dsimp only
    simp only [run_bind, RETIRE_SUCCESS]
    erw [written]
    rfl

theorem lengthAt {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (c : Cursor p initial base 19 s)
    (source : s.regs.get? .x26 = some (scratch initial)) :
    let t := writeAdvance base 19 s .x12 (length p initial) (sitePC base 20)
    BodyReplay base (link initial) s [event base 19 (lengthAddress initial)] t ∧ Cursor p initial base 20 t := by
  let u := prepared base 19 s
  have frame : Frame p initial u := c.frame.put .nextPC _ (by decide)
  have read : Gpr.read u .x26 = some (scratch initial) := (read_put_other _ _ _ _ (by decide)).trans source
  have hit : (lengthLoan initial).Contains (lengthAddress initial) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using length_span entry 0 (by decide)
  have ram := (entry.platform.lengthRam u frame.stable).ordinary
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile u frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := word_vmem_from_RAM status mode atStatus mprv user translation ram entry.lengthAligned
  have grant := run_data entry frame .x26 (scratch initial) 72 read 8 (.inl hit) low
  change (vmem_read (.Regidx 26) 72 8 (.Load .Data) false false false).run u =
    .ok (.Ok (mappedBytes (view p u) (lengthAddress initial) 8)) u at grant
  rw [frame.lengthWord entry] at grant
  refine c.writeAt entry .x12 _ _ ?_ rfl ?_
  · change (executeScalar (.LOAD (72, .Regidx 26, .Regidx 12, false, 8))).run u = _
    exact execute_load .x26 .x12 72 false 8 (.inr rfl) _ grant
      (by
        change (wX_bits (.Regidx 12) ((length p initial).signExtend 64)).run u = _
        rw [BitVec.signExtend_eq]
        exact Gpr.run_write u .x12 (length p initial))
  · have effect : effectiveAddress s (siteAt 19) = lengthAddress initial := by
      change (s.regs.get? .x26).getD 0 + 72#64 = _
      rw [source]
      rfl
    simp only [observed, event, effect]

end Discv5.ReqidOut.RISCV64
