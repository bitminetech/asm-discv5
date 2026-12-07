import Proofs.Discv5CandidateFindRISCV64Prepare
import Proofs.Discv5IPLANRISCV64Paths

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Reference.CandidateFind
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem address_span {r : Region} {off width : Nat} (valid : r.Valid) (fits : off + width ≤ r.size) :
    Span r (r.base + BitVec.ofNat 64 off) width := by
  intro i hi
  unfold Region.Valid at valid
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show off + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + (off + i) < 2^64 by omega)]
  omega

theorem count_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Span (tableLoan s) (countAddress s) 8 := address_span entry.tableValid (by decide : 48 + 8 ≤ 1848)

theorem id_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) {i : Nat}
    (listed : i < capacity) :
    Span (tableLoan s) (Discv5.Reference.CandidateFind.slotAddress (lookup s) i) 32 := by
  apply address_span entry.tableValid
  change arrayOffset + i * slotSize + 32 ≤ lookupSize
  unfold lookupSize arrayOffset slotSize capacity at *
  omega

theorem id_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) {i : Nat}
    (listed : i < capacity) :
    (Region.mk (Discv5.Reference.CandidateFind.slotAddress (lookup s) i) 32).Valid := by
  have extent := entry.tableValid
  change (lookup s).toNat + lookupSize ≤ 2^64 at extent
  change (Discv5.Reference.CandidateFind.slotAddress (lookup s) i).toNat + 32 ≤ 2^64
  unfold lookupSize capacity arrayOffset slotSize at extent
  unfold capacity at listed
  unfold Discv5.Reference.CandidateFind.slotAddress arrayOffset slotSize
  have small : 56 + i * 112 < 2^64 := by omega
  have noWrap : (lookup s).toNat + (56 + i * 112) < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt noWrap]
  omega

theorem data_unchanged {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) {a : Address} (inside : InputData s a) :
    (view p t).byteAt a = (view p s).byteAt a :=
  congrArg (fun o : Option (BitVec 8) => o.getD 0)
    (frame.outside (p.physical a) (fun ⟨loan, granted, eq⟩ =>
      entry.platform.disjoint a loan (.inr inside) granted eq))

theorem mapped_congr (p q : LinuxMapping) (a : Address) (n : Nat)
    (same : ∀ j < n, p.byteAt (a + BitVec.ofNat 64 j) = q.byteAt (a + BitVec.ofNat 64 j)) :
    mappedBytes p a n = mappedBytes q a n := by
  match n with
  | 0 => rfl
  | 1 =>
    simpa using same 0 (by decide)
  | n + 2 =>
    have left := same 0 (by omega)
    have rest : ∀ j < n + 1, p.byteAt (a + 1#64 + BitVec.ofNat 64 j) =
        q.byteAt (a + 1#64 + BitVec.ofNat 64 j) := by
      intro j visit
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + j) (by omega)
    have agree := mapped_congr p q (a + 1#64) (n + 1) rest
    simp only [mappedBytes, agree]
    rw [BitVec.add_zero] at left
    rw [left]

theorem count_unchanged {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) :
    mappedBytes (view p t) (countAddress s) 8 = mappedBytes (view p s) (countAddress s) 8 :=
  mapped_congr _ _ _ _ (fun j fit => data_unchanged entry frame (.inl (count_span entry j fit)))

theorem load_count_word {p : Placement} {initial s : Machine} {base : Address} (entry : Entry p initial base)
    (frame : Frame p initial s) (reg : s.regs.get? .x9 = some (lookup initial)) :
    (vmem_read (.Regidx 9) 48#64 8 (.Load .Data) false false false).run s =
    .ok (.Ok (mappedBytes (view p initial) (countAddress initial) 8)) s := by
  have first : (tableLoan initial).Contains (countAddress initial) := by simpa using count_span entry 0 (by decide)
  have read : (rX_bits (.Regidx 9#5)).run s = .ok (lookup initial) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x9 _ reg]
  have addr : (get_transformed_data_addr (.Regidx 9#5) 48#64 (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (countAddress initial))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read,
      show lookup initial + 48#64 = countAddress initial from rfl,
      entry.platform.readAddress s frame.stable _ (.inl (.inl first))]
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile s frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have ram := (entry.platform.countRam s frame.stable).ordinary
  have value := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mprv user translation ram entry.countAligned
  rw [count_unchanged entry frame] at value
  simp only [EStateM.run] at addr value
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, value]

end Discv5.CandidateFind.RISCV64
