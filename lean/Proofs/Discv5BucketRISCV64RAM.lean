import Models.Discv5BucketRISCV64
import Proofs.Discv5IPLANRISCV64RAM
import Models.Discv5StoreBERISCV64RAM

noncomputable section

namespace Discv5.Bucket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.IPLAN.RISCV64 (read_word_aligned read_word_single_page)
open Discv5.StoreBE.RISCV64 (patchRAM)

def patchWord (s : RAMMachine) (physical value : Address) : RAMMachine :=
  (List.range 8).foldl
    (fun m i => patchRAM m (physical + BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8)) s

private theorem patch_each_frame {ordinary : Address → Prop} {physical value : Address}
    (indices : List Nat) (initial : RAMMachine)
    (inside : ∀ i ∈ indices, ordinary (physical + BitVec.ofNat 64 i)) :
    RAMFrame ordinary initial (indices.foldl
      (fun m i => patchRAM m (physical + BitVec.ofNat 64 i) ((value >>> (8 * i)).setWidth 8)) initial) := by
  induction indices generalizing initial with
  | nil => exact .refl _ _
  | cons i tail ih =>
    exact (RAMFrame.insert (inside i List.mem_cons_self) _).trans
      (ih _ (fun j member => inside j (List.mem_cons_of_mem _ member)))

theorem patch_word_frame {ordinary : Address → Prop} {physical value : Address} {s : RAMMachine}
    (inside : ∀ i < 8, ordinary (physical + BitVec.ofNat 64 i)) :
    RAMFrame ordinary s (patchWord s physical value) :=
  patch_each_frame _ s (fun _ member => inside _ (List.mem_range.mp member))

theorem patch_word_outside {physical value addr : Address} {s : RAMMachine}
    (apart : ∀ i < 8, addr ≠ physical + BitVec.ofNat 64 i) :
    (patchWord s physical value).mem[addr.toNat]? = s.mem[addr.toNat]? := by
  have together : RAMFrame (fun p => ∃ i < 8, p = physical + BitVec.ofNat 64 i) s
      (patchWord s physical value) := patch_word_frame (fun i hi => ⟨i, hi, rfl⟩)
  exact together addr (fun ⟨i, hi, hit⟩ => apart i hi hit)

/-- This lease describes the ordinary RAM edge reached by Sail after virtual
translation and PMA checking. The caller grants the eight byte cells at the
exact physical backing. The store instruction still computes its address and
its complete source operand through the pinned Sail handlers. -/
structure OrdinaryWordWrite (s : RAMMachine) (address physical : Address) : Prop where
  trans : (translateAddr (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Ok (.Physaddr physical, .PBMT_PMA, ())) s
  permit : (mem_write_ea (.Physaddr physical) 8 (.Store .Data) .PBMT_PMA false false false).run s =
    .ok (.Ok ()) s
  data : ∀ word : Address,
    (mem_write_value (.Physaddr physical) 8 word (.Store .Data) .PBMT_PMA false false false).run s =
      .ok (.Ok true) (patchWord s physical word)
  unmasked : (transform_effective_address (.Virtaddr address) (.Store .Data)).run s =
    .ok (.Virtaddr address) s
  mstatus : ∃ bits : Address, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  user : s.regs.get? .cur_privilege = some .User
  translationMode : ∃ mode, (LeanRV64D.Functions.translationMode .User).run s = .ok mode s

theorem virtualWordWrite {s : RAMMachine} {address physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0) (word : Address) :
    (vmem_write_addr (.Virtaddr address) 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User ram.user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := read_word_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := read_word_single_page s address aligned
  have data := ram.data word
  have low : Sail.BitVec.extractLsb word 63 0 = word := by
    change word.extractLsb' 0 64 = word
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

theorem registerWordWrite {s : RAMMachine} {address base offset physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x2 = some base) (addressAt : base + offset = address) (word : Address) :
    (vmem_write (.Regidx 2) offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have read : (rX_bits (.Regidx 2#5)).run s = .ok base s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x2 base pointer]
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem run_store_word {s : RAMMachine} {address base physical word : Address} (reg : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x2 = some base) (addressAt : base + sign_extend (m := 64) imm = address)
    (source : (rX_bits reg).run s = .ok word s) :
    (execute_STORE imm reg (.Regidx 2) 8).run s = .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := registerWordWrite ram aligned pointer addressAt word
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [low, writes]
  rfl

end Discv5.Bucket.RISCV64
