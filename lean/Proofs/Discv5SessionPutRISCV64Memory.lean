import Proofs.Discv5SessionPutRISCV64Execute
import Proofs.Discv5IPLANRISCV64RAM

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.SessionFind.RISCV64 (executeScalar)
open Discv5.Bucket.RISCV64 (Placement view patchWord OrdinaryWordWrite virtualWordWrite)

private theorem run_store_address {s : Machine} {address origin offset physical : Address}
    (reg : regidx)
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : (rX_bits reg).run s = .ok origin s) (addressAt : origin + offset = address)
    (word : Address) :
    (vmem_write reg offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at pointer unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointer, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem store_word {s : Machine} {address origin physical word : Address} (reg source : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : (rX_bits reg).run s = .ok origin s) (addressAt : origin + imm.signExtend 64 = address)
    (data : (rX_bits source).run s = .ok word s) :
    (executeScalar (.STORE (imm, source, reg, 8))).run s =
      .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := run_store_address reg ram aligned pointer addressAt word
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  change (execute_STORE imm source reg 8).run s = _
  simp only [execute_STORE, run_bind, run_pure, width, data]
  erw [low, writes]
  rfl

theorem load_address {s : Machine} {origin off : Address} {mapping : LinuxMapping} {width : Nat}
    (src : regidx) (known : (rX_bits src).run s = .ok origin s)
    (unmasked : (transform_effective_address (.Virtaddr (origin + off)) (.Load .Data)).run s =
      .ok (.Virtaddr (origin + off)) s)
    (ram : (vmem_read_addr (.Virtaddr (origin + off)) width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping (origin + off) width)) s) :
    (vmem_read src off width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping (origin + off) width)) s := by
  have address : (get_transformed_data_addr src off (.Load .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (origin + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, known,
      unmasked]
  simp only [EStateM.run] at address ram
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, address, ram]

theorem load_word {p : Placement} {initial s t : Machine} {base origin : Address}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (src dst : regidx) (imm : BitVec 12) (known : (rX_bits src).run s = .ok origin s)
    (span : SpanOf (Readable p initial) (origin + imm.signExtend 64) 8)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0)
    (written : (wX_bits dst (mappedBytes (view p s) (origin + imm.signExtend 64) 8)).run s = .ok () t) :
      (executeScalar (.LOAD (imm, src, dst, false, 8))).run s = .ok (.Retire_Success ()) t := by
  let addr := origin + imm.signExtend 64
  obtain ⟨status, mode, reg, mprv, translation⟩ := entry.platform.dataProfile s frame.1
  have user := (frame.1.1.registers .cur_privilege rfl).trans entry.platform.user
  have hit : Readable p initial addr := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span 0 (by decide)
  have ram := (entry.platform.wordRAM s frame.1 addr span aligned).ordinary
  have read := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode reg mprv user translation ram aligned
  have grant := load_address src known (entry.platform.address s frame.1 addr hit) read
  change (execute_LOAD imm src dst false 8).run s = _
  simp only [execute_LOAD, run_bind, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  erw [show (LeanRV64D.assert ((8 : Nat) ≤b Functions.xlen_bytes)
    "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s from rfl]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind, RETIRE_SUCCESS]
  have extended : extend_value false (mappedBytes (view p s) addr 8) =
      mappedBytes (view p s) addr 8 := BitVec.signExtend_eq _
  erw [extended, written]
  rfl

end Discv5.SessionPut.RISCV64
