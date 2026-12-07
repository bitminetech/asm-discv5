import Proofs.Discv5RequestMatchRISCV64Scalar
import Proofs.Discv5RequestMatchRISCV64Loans
import Proofs.Discv5IPLANRISCV64RAM

namespace Discv5.RequestMatch.RISCV64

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
    (entry : Entry p initial base) (c : Cursor p initial base 18 s)
    (source : s.regs.get? .x26 = some (scratch initial)) :
    let t := writeAdvance base 18 s .x5 (statePointer p initial) (sitePC base 19)
    BodyReplay base (link initial) s [event base 18 (context initial)] t ∧ Cursor p initial base 19 t := by
  let u := prepared base 18 s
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
  · have effect : effectiveAddress s (siteAt 18) = context initial := by
      change (s.regs.get? .x26).getD 0 + 8#64 = _
      rw [source]
      rfl
    simp only [observed, event, effect]

theorem slot_byteAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 60}
    (entry : Entry p initial base) (c : Cursor p initial base i s) {index off : Nat}
    (listed : index < slotCount) (fits : off < slotSize)
    (source : s.regs.get? .x20 = some (slotAddress (table p initial) index))
    (word : (BitVec.ofNat 12 off).signExtend 64 = BitVec.ofNat 64 off)
    (op : (siteAt i).scalar = .LOAD (BitVec.ofNat 12 off, .Regidx 20, .Regidx 5, true, 1))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let address := slotAddress (table p initial) index + BitVec.ofNat 64 off
    let t := writeAdvance base i s .x5 (((view p initial).byteAt address).zeroExtend 64) (sitePC base j)
    BodyReplay base (link initial) s [event base i address] t ∧ Cursor p initial base j t := by
  let u := prepared base i s
  let start := slotAddress (table p initial) index
  let address := start + BitVec.ofNat 64 off
  have frame : Frame p initial u := c.frame.put .nextPC _ (by decide)
  have read : Gpr.read u .x20 = some start := (read_put_other _ _ _ _ (by decide)).trans source
  have hit : (tableLoan p initial).Contains address := table_point entry listed fits
  have ram := (entry.platform.bytesRam u frame.stable address (.inl hit)).ordinary
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile u frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := byte_vmem_from_RAM status mode atStatus mprv user translation ram
  have grant := run_data entry frame .x20 start (BitVec.ofNat 64 off) read 1 (.inr (.inl hit)) low
  change (vmem_read (.Regidx 20) (BitVec.ofNat 64 off) 1 (.Load .Data) false false false).run u =
    .ok (.Ok ((view p u).byteAt address)) u at grant
  have v : (view p u).byteAt address = (view p initial).byteAt address := frame.tableByte entry listed fits
  rw [v, ← word] at grant
  refine c.writeAt entry .x5 _ _ ?_ next ?_
  · rw [op]
    exact execute_load .x20 .x5 _ true 1 (.inl rfl) _ grant (Gpr.run_write u .x5 _)
  · have effect : effectiveAddress s (siteAt i) = address := by
      unfold effectiveAddress
      rw [op]
      change (s.regs.get? .x20).getD 0 + (BitVec.ofNat 12 off).signExtend 64 = _
      rw [source, word]
      rfl
    simp only [observed, event, effect]
    rfl

theorem request_wordAt {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (c : Cursor p initial base 27 s) {index : Nat}
    (listed : index < slotCount) (source : s.regs.get? .x20 = some (slotAddress (table p initial) index)) :
    let address := slotAddress (table p initial) index + 104#64
    let t := writeAdvance base 27 s .x5 (slotData p initial index).requestId (sitePC base 28)
    BodyReplay base (link initial) s [event base 27 address] t ∧ Cursor p initial base 28 t := by
  let u := prepared base 27 s
  let start := slotAddress (table p initial) index
  let address := start + 104#64
  have frame : Frame p initial u := c.frame.put .nextPC _ (by decide)
  have read : Gpr.read u .x20 = some start := (read_put_other _ _ _ _ (by decide)).trans source
  have hit : (tableLoan p initial).Contains address := table_point entry listed (off := 104) (by decide)
  have safe := slot_word_aligned entry listed
  have ram := (entry.platform.requestReadRam u frame.stable address
    (table_span entry listed (off := 104) (width := 8) (by decide)) safe).ordinary
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile u frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := word_vmem_from_RAM status mode atStatus mprv user translation ram safe
  have grant := run_data entry frame .x20 start 104 read 8 (.inr (.inl hit)) low
  change (vmem_read (.Regidx 20) 104 8 (.Load .Data) false false false).run u =
    .ok (.Ok (mappedBytes (view p u) address 8)) u at grant
  have v : mappedBytes (view p u) address 8 = (slotData p initial index).requestId := frame.tableWord entry listed
  rw [v] at grant
  refine c.writeAt entry .x5 _ _ ?_ rfl ?_
  · change (executeScalar (.LOAD (104, .Regidx 20, .Regidx 5, false, 8))).run u = _
    exact execute_load .x20 .x5 104 false 8 (.inr rfl) _ grant (by
      change (wX_bits (.Regidx 5) ((slotData p initial index).requestId.signExtend 64)).run u = _
      rw [BitVec.signExtend_eq]
      exact Gpr.run_write u .x5 _)
  · have effect : effectiveAddress s (siteAt 27) = address := by
      change (s.regs.get? .x20).getD 0 + 104#64 = _
      rw [source]
      rfl
    simp only [observed, event, effect]
    rfl

end Discv5.RequestMatch.RISCV64
