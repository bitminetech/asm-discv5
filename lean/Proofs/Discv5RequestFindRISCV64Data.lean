import Proofs.Discv5RequestFindRISCV64Scalar
import Proofs.Discv5RequestFindRISCV64Loans
import Proofs.Discv5IPLANRISCV64RAM

namespace Discv5.RequestFind.RISCV64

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

theorem contextAt {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (c : Cursor p initial base 16 s)
    (source : s.regs.get? .x26 = some (scratch initial)) :
    let t := writeAdvance base 16 s .x5 (statePointer p initial) (sitePC base 17)
    BodyReplay base (link initial) s [event base 16 (context initial)] t ∧ Cursor p initial base 17 t := by
  let u := prepared base 16 s
  have frame : Frame p initial u := c.frame.put .nextPC _ (by decide)
  have read : Gpr.read u .x26 = some (scratch initial) := (read_put_other _ _ _ _ (by decide)).trans source
  have hit : (contextLoan initial).Contains (context initial) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using context_span entry 0 (by decide)
  have ram := (entry.platform.contextRam u frame.stable).ordinary
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile u frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := word_vmem_from_RAM status mode atStatus mprv user translation ram entry.contextAligned
  have grant := run_data entry frame .x26 (scratch initial) 8 read 8 (.inl hit) low
  change (vmem_read (.Regidx 26) 8 8 (.Load .Data) false false false).run u =
    .ok (.Ok (mappedBytes (view p u) (context initial) 8)) u at grant
  rw [frame.context entry] at grant
  refine c.writeAt entry .x5 _ _ ?_ rfl ?_
  · change (executeScalar (.LOAD (8, .Regidx 26, .Regidx 5, false, 8))).run u = _
    exact execute_load .x26 .x5 8 false 8 (.inr rfl) _ grant
      (by
        change (wX_bits (.Regidx 5) ((statePointer p initial).signExtend 64)).run u = _
        rw [BitVec.signExtend_eq]
        exact Gpr.run_write u .x5 (statePointer p initial))
  · have effect : effectiveAddress s (siteAt 16) = context initial := by
      change (s.regs.get? .x26).getD 0 + 8#64 = _
      rw [source]
      rfl
    simp only [observed, event, effect]

theorem markerAt {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (c : Cursor p initial base 21 s) {index : Nat}
    (listed : index < slotCount) (source : s.regs.get? .x18 = some (slotAddress (table p initial) index)) :
    let address := slotAddress (table p initial) index + 124#64
    let t := writeAdvance base 21 s .x5 ((slotData p initial index).marker.zeroExtend 64) (sitePC base 22)
    BodyReplay base (link initial) s [event base 21 address] t ∧ Cursor p initial base 22 t := by
  let u := prepared base 21 s
  let start := slotAddress (table p initial) index
  let address := start + 124#64
  have frame : Frame p initial u := c.frame.put .nextPC _ (by decide)
  have read : Gpr.read u .x18 = some start := (read_put_other _ _ _ _ (by decide)).trans source
  have hit : (tableLoan p initial).Contains address := by
    have h := table_span entry listed (off := 124) (width := 1) (by decide) 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have ram := (entry.platform.bytesRam u frame.stable address (.inl hit)).ordinary
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile u frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := byte_vmem_from_RAM status mode atStatus mprv user translation ram
  have grant := run_data entry frame .x18 start 124 read 1 (.inr (.inl hit)) low
  change (vmem_read (.Regidx 18) 124 1 (.Load .Data) false false false).run u =
    .ok (.Ok ((view p u).byteAt address)) u at grant
  have v : (view p u).byteAt address = (slotData p initial index).marker := frame.marker entry listed
  rw [v] at grant
  refine c.writeAt entry .x5 _ _ ?_ rfl ?_
  · change (executeScalar (.LOAD (124, .Regidx 18, .Regidx 5, true, 1))).run u = _
    exact execute_load .x18 .x5 124 true 1 (.inl rfl) _ grant (Gpr.run_write u .x5 _)
  · have effect : effectiveAddress s (siteAt 21) = address := by
      change (s.regs.get? .x18).getD 0 + 124#64 = _
      rw [source]
      rfl
    simp only [observed, event, effect]
    rfl

end Discv5.RequestFind.RISCV64
