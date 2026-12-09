import Proofs.Discv5SendPacketRISCV64StackMemory
import Proofs.Discv5IPLANRISCV64Paths
import Proofs.Discv5ActionRISCV64Memory

namespace Discv5.SendPacket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patch_word_outside)

set_option maxRecDepth 4096

private theorem separate_slot_bytes {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) {i j a b : Nat} (fitI : i < 13) (fitJ : j < 13)
    (fitA : a < 8) (fitB : b < 8) (apart : i ≠ j) :
    p.physical (spillSlot s i) + BitVec.ofNat 64 a ≠ p.physical (spillSlot s j) + BitVec.ofNat 64 b := by
  obtain ⟨spanI, alignedI⟩ := spill_slot entry i fitI
  obtain ⟨spanJ, alignedJ⟩ := spill_slot entry j fitJ
  have ownsI (n : Nat) (hn : n < 8) : CanWrite p s (spillSlot s i + BitVec.ofNat 64 n) := .inl (.inl (spanI n hn))
  have ownsJ (n : Nat) (hn : n < 8) : CanWrite p s (spillSlot s j + BitVec.ofNat 64 n) := .inl (.inl (spanJ n hn))
  rw [← entry.platform.contiguous _ ownsI alignedI a fitA,
    ← entry.platform.contiguous _ ownsJ alignedJ b fitB]
  intro eq
  have virtual := entry.platform.writeDistinct _ _ (ownsI a fitA) (ownsJ b fitB) eq
  change (stack s).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 a =
    (stack s).base + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b at virtual
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at virtual
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj (stack s).base).mp virtual)
  have sums : 8 * i + a = 8 * j + b := by
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * i + a < 2^64 by omega),
      Nat.mod_eq_of_lt (show 8 * j + b < 2^64 by omega)] using offsets
  omega

private theorem initial_spill_byte {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (n i a : Nat) (fit : n ≤ 13) (hit : i < n) (byte : a < 8) :
    (spillMemory p s n).mem[(p.physical (spillSlot s i) + BitVec.ofNat 64 a).toNat]? =
      some ((snapshot s i >>> (8 * a)).setWidth 8) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold Discv5.Bucket.RISCV64.spillMemory
    by_cases atEnd : i = n
    · subst i
      exact Discv5.Action.RISCV64.patch_word_byte _ _ _ _ byte
    · rw [patch_word_outside (fun j jFits => separate_slot_bytes entry (by omega) (by omega) byte jFits atEnd)]
      exact ih (by omega) (by omega)

theorem saved_word {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (cells : stackCells p s t) (i : Nat) (fit : i < 13) :
    mappedBytes (view p t) (spillSlot s i) 8 = snapshot s i := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bits
  have byte : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := by omega
  have split : 8 * (bit / 8) + bit % 8 = bit := by omega
  obtain ⟨span, aligned⟩ := spill_slot entry i fit
  have owns (n : Nat) (hn : n < 8) : CanWrite p s (spillSlot s i + BitVec.ofNat 64 n) := .inl (.inl (span n hn))
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p t) (spillSlot s i) (bit / 8) byte)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, split] at octet
  rw [octet]
  change ((t.mem[(p.physical (spillSlot s i + BitVec.ofNat 64 (bit / 8))).toNat]?).getD 0).getLsbD _ = _
  rw [cells _ (span _ byte), entry.platform.contiguous _ owns aligned _ byte,
    initial_spill_byte entry 13 i _ (by decide) fit byte]
  simp [BitVec.getLsbD_ushiftRight, inside, split]

theorem load_saved_word {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (frame : Frame p s t) (reg : regidx) (off : Address)
    (source : (rX_bits reg).run t = .ok (stack s).base t)
    (span : Span (stack s) ((stack s).base + off) 8) (aligned : ((stack s).base + off).toNat % 8 = 0) :
    (vmem_read reg off 8 (.Load .Data) false false false).run t =
      .ok (.Ok (mappedBytes (view p t) ((stack s).base + off) 8)) t := by
  have first : (stack s).Contains ((stack s).base + off) := by simpa using span 0 (by decide)
  have addr : (get_transformed_data_addr reg off (.Load .Data) 8).run t =
      .ok (.Ext_DataAddr_OK (.Virtaddr ((stack s).base + off))) t := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, source,
      entry.platform.readAddress t frame.stable _ (.inr (.inl (.inl first)))]
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile t frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have ram := (entry.platform.readWord t frame.stable _ (fun i hi => .inr (.inl (.inl (span i hi)))) aligned).ordinary
  have value := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mprv user translation ram aligned
  simp only [EStateM.run] at addr value
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, value]

end Discv5.SendPacket.RISCV64
