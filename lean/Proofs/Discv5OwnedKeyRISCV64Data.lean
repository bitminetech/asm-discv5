import Proofs.Discv5OwnedKeyRISCV64Scalar
import Proofs.Discv5OwnedKeyRISCV64Loans
import Proofs.RISCV64LinuxRAMData

namespace Discv5.OwnedKey.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

private theorem run_data {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (src : Gpr) (origin off : Address) (known : src.read s = some origin) (width : Nat)
    (allowed : InputData initial base (origin + off))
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

theorem metadataAt {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 48}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (candidate : Candidate) {off : Nat} (fits : off < 2)
    (source : s.regs.get? .x19 = some (rowAddress base candidate.val))
    (word : (BitVec.ofNat 12 off).signExtend 64 = BitVec.ofNat 64 off)
    (op : (siteAt i).scalar = .LOAD (BitVec.ofNat 12 off, .Regidx 19, .Regidx 5, true, 1))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let address := rowAddress base candidate.val + BitVec.ofNat 64 off
    let t := writeAdvance base i s .x5 (((view p initial).byteAt address).zeroExtend 64) (sitePC base j)
    BodyReplay base (link initial) s [event base i address] t ∧ Cursor p initial base j t := by
  let u := prepared base i s
  let start := rowAddress base candidate.val
  let address := start + BitVec.ofNat 64 off
  have frame : Frame p initial u := c.frame.put .nextPC _ (by decide)
  have read : Gpr.read u .x19 = some start := (read_put_other _ _ _ _ (by decide)).trans source
  have hit : (metadata base).Contains address := metadata_point entry candidate off fits
  have ram := (entry.platform.bytesRam u frame.stable address (.inr (.inl hit))).ordinary
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile u frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := byte_vmem_from_RAM status mode atStatus mprv user translation ram
  have grant := run_data entry frame .x19 start (BitVec.ofNat 64 off) read 1 (.inr (.inl hit)) low
  change (vmem_read (.Regidx 19) (BitVec.ofNat 64 off) 1 (.Load .Data) false false false).run u =
    .ok (.Ok ((view p u).byteAt address)) u at grant
  have v : (view p u).byteAt address = (view p initial).byteAt address := frame.data entry (.inr (.inl hit))
  rw [v, ← word] at grant
  refine c.writeAt entry .x5 _ _ ?_ next ?_
  · rw [op]
    exact execute_load .x19 .x5 _ true 1 (.inl rfl) _ grant (Gpr.run_write u .x5 _)
  · have effect : effectiveAddress s (siteAt i) = address := by
      unfold effectiveAddress
      rw [op]
      change (s.regs.get? .x19).getD 0 + (BitVec.ofNat 12 off).signExtend 64 = _
      rw [source, word]
      rfl
    simp only [observed, event, effect]
    rfl

end Discv5.OwnedKey.RISCV64
