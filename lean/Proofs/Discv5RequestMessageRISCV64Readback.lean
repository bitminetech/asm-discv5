import Proofs.Discv5RequestMessageRISCV64Spills
import Proofs.Discv5IPLANRISCV64Paths
import Proofs.Discv5StoreBERISCV64Contract
import Proofs.Discv5BucketRISCV64Readback

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view patchWord savedGpr run_store_word patch_word_outside add_immediate)
open Discv5.StoreBE.RISCV64 (patchRAM patchRAM_at patchRAM_outside)
open Discv5.IPLAN.RISCV64 (mapped_octet word_vmem_from_RAM)
open Discv5.LogDistance.RISCV64 (Machine)

private theorem patch_word_byte (s : Machine) (physical value : Address) (i : Nat) (within : i < 8) :
    (patchWord s physical value).mem[(physical + BitVec.ofNat 64 i).toNat]? =
      some ((value >>> (8 * i)).setWidth 8) := by
  let write := fun (m : Machine) (j : Nat) =>
    patchRAM m (physical + BitVec.ofNat 64 j) ((value >>> (8 * j)).setWidth 8)
  have indexed (n : Nat) (fit : n ≤ 8) (hit : i < n) :
      ((List.range n).foldl write s).mem[(physical + BitVec.ofNat 64 i).toNat]? =
        some ((value >>> (8 * i)).setWidth 8) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases same : i = n
      · subst i
        exact patchRAM_at _ _ _
      · change (patchRAM _ _ _).mem[_]? = _
        rw [patchRAM_outside]
        · exact ih (by omega) (by omega)
        · intro eq
          apply same
          have addressEq := BitVec.eq_of_toNat_eq eq
          have indexEq : BitVec.ofNat 64 i = BitVec.ofNat 64 n := by
            have cancel := congrArg (fun a : Address => a - physical) addressEq
            simpa [BitVec.add_comm physical] using cancel
          have naturals := congrArg BitVec.toNat indexEq
          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)] using naturals
  exact indexed 8 (by decide) within

private theorem distinct_slot_bytes {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i j a b : Nat} (fitI : i < 13) (fitJ : j < 13) (fitA : a < 8) (fitB : b < 8) (apart : i ≠ j) :
    p.physical (spillSlot s i) + BitVec.ofNat 64 a ≠ p.physical (spillSlot s j) + BitVec.ofNat 64 b := by
  obtain ⟨spanI, alignedI⟩ := spill_slot entry i fitI
  obtain ⟨spanJ, alignedJ⟩ := spill_slot entry j fitJ
  rw [← entry.platform.contiguous _ 8 (.inr rfl) ⟨stack s, by simp [owned], spanI⟩ alignedI a fitA,
    ← entry.platform.contiguous _ 8 (.inr rfl) ⟨stack s, by simp [owned], spanJ⟩ alignedJ b fitB]
  intro eq
  have virtual := entry.platform.ownedDistinct _ _ ⟨stack s, by simp [owned], spanI a fitA⟩
    ⟨stack s, by simp [owned], spanJ b fitB⟩ eq
  change (stack s).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 a =
    (stack s).base + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b at virtual
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at virtual
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj (stack s).base).mp virtual)
  have sums : 8 * i + a = 8 * j + b := by
    simpa [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 8 * i + a < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * j + b < 2 ^ 64 by omega)] using offsets
  omega

private theorem spill_byte {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (n i a : Nat) (fit : n ≤ 13) (hit : i < n) (byte : a < 8) :
    (spillMemory p s n).mem[(p.physical (spillSlot s i) + BitVec.ofNat 64 a).toNat]? =
      some ((snapshot s i >>> (8 * a)).setWidth 8) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (patchWord (spillMemory p s n) (p.physical (spillSlot s n)) (snapshot s n)).mem[_]? = _
    by_cases atEnd : i = n
    · subst i
      exact patch_word_byte _ _ _ _ byte
    · rw [patch_word_outside (fun j jFits =>
        distinct_slot_bytes entry (by omega) (by omega) byte jFits atEnd)]
      exact ih (by omega) (by omega)

def StackCells (p : Placement) (s t : Machine) : Prop :=
  ∀ a, (stack s).Contains a → t.mem[(p.physical a).toNat]? = (spillMemory p s 13).mem[(p.physical a).toNat]?

theorem saved_word {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (same : StackCells p s t) (i : Nat) (fit : i < 13) :
    mappedBytes (view p t) (spillSlot s i) 8 = snapshot s i := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  obtain ⟨span, aligned⟩ := spill_slot entry i fit
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (view p t) (spillSlot s i) (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, bitSplit] at octet
  rw [octet]
  change ((t.mem[(p.physical (spillSlot s i + BitVec.ofNat 64 (bit / 8))).toNat]?).getD 0).getLsbD _ = _
  rw [same _ (span _ byteFits), entry.platform.contiguous _ 8 (.inr rfl) ⟨stack s, by simp [owned], span⟩ aligned _ byteFits,
    spill_byte entry 13 i _ (by decide) fit byteFits]
  simp [BitVec.getLsbD_ushiftRight, inside, bitSplit]

theorem load_stack_word {p : Placement} {initial s : Machine} {base : Address} (entry : Entry p initial base)
    (frame : Frame p initial s) (pointer off : Address) (reg : s.regs.get? .x2 = some pointer)
    (span : Span (stack initial) (pointer + off) 8) (aligned : (pointer + off).toNat % 8 = 0) :
    (vmem_read (.Regidx 2) off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) (pointer + off) 8)) s := by
  have first : (stack initial).Contains (pointer + off) := by simpa using span 0 (by decide)
  have read : (rX_bits (.Regidx 2)).run s = .ok pointer s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x2 pointer reg]
  have addr : (get_transformed_data_addr (.Regidx 2#5) off (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (pointer + off))) s := by
    change (get_transformed_data_addr (.Regidx 2) off (.Load .Data) 8).run s = _
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read,
      entry.platform.readAddress s frame.stable _ ⟨stack initial, by simp, first⟩]
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile s frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have ram := (entry.platform.readRam s frame.stable _ 8 (.inr (.inr rfl)) ⟨stack initial, by simp, span⟩ aligned).ordinary
  have value := word_vmem_from_RAM status mode atStatus mprv user translation ram aligned
  simp only [EStateM.run] at addr value
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, value]

theorem execute_stack_load {s t : Machine} (imm : BitVec 12) (dst : regidx) (value : Address)
    (grant : (vmem_read (.Regidx 2) (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok value) s)
    (written : (wX_bits dst value).run s = .ok () t) :
    (executeScalar (.LOAD (imm, .Regidx 2, dst, false, 8))).run s = .ok (.Retire_Success ()) t := by
  exact Discv5.Bucket.RISCV64.execute_stack_load imm dst value grant written

end Discv5.RequestMessage.RISCV64
