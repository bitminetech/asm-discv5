import Proofs.Discv5IPFitsRISCV64Slot
import Proofs.Discv5PrefixEqualRISCV64Fetch
import Equal.Discv5PrefixEqualRISCV64
import Proofs.Discv5IPFitsRISCV64Reference

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

/-- Derive the comparator's RAM and permission grants from the caller's actual
inherited grants, for any two regions covered by its input leases. -/
theorem prefix_boundary {p : Placement} {initial u : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial u) (left right : Region)
    (loan : ∀ addr, left.Contains addr ∨ right.Contains addr → InputData p initial addr) :
    Discv5.Model.PrefixEqual.RISCV64.LinuxBoundary (view p u) u (prefixCode base) left right := by
  let inherited := fun t (kept : Discv5.Model.PrefixEqual.RISCV64.Preserves u t) => frame.prefixFrame kept
  constructor
  · exact (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  · intro t kept
    exact entry.platform.profile t (inherited t kept).stable
  · intro t kept addr width hw span
    have grant := (entry.platform.fetchRam t (inherited t kept).stable addr width hw (.inr (.inr span))).ordinary
    have same : view p t = view p u := by simp only [view, kept.memory]
    simpa only [same] using grant
  · intro t kept addr h
    have data := loan addr h
    have span : ∀ i < 1, InputData p initial (addr + BitVec.ofNat 64 i) := by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa using data
    have grant := (entry.platform.inputRam t (inherited t kept).stable addr 1 (.inl rfl) (Nat.mod_one _) span).ordinary
    have same : view p t = view p u := by simp only [view, kept.memory]
    simpa only [same] using grant
  · intro t kept addr h
    exact entry.platform.readAddress t (inherited t kept).stable addr (.inl (loan addr h))
  · obtain ⟨status, mode, hs, hm, ht⟩ := entry.platform.dataProfile u frame.stable
    exact ⟨status, hs, hm⟩
  · intro t kept
    obtain ⟨status, mode, hs, hm, ht⟩ := entry.platform.dataProfile t (inherited t kept).stable
    exact ⟨mode, ht⟩
  · intro addr h
    exact entry.platform.execGrant addr (.inr (.inr h))
  · intro addr h
    exact entry.platform.readGrant addr (.inl (loan addr h))


theorem prefix_image {p : Placement} {initial u : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial u) :
    Discv5.Model.PrefixEqual.RISCV64.ImageMapped (view p u) (prefixTarget base) := by
  intro i hi
  have span := address_span entry.prefixValid (off := i) (width := 1) (by
    change i < 60 at hi
    change i + 1 ≤ 60
    omega)
  have owned := span 0 (by decide)
  have same := code_unchanged entry frame (.inr (.inr (by simpa using owned)))
  have loaded := entry.prefixLoaded i (by simpa [Discv5.Model.PrefixEqual.RISCV64.linkedBytes] using hi)
  have eq : Discv5.Model.PrefixEqual.RISCV64.linkedBytes[i]! =
      Discv5.Model.PrefixEqual.Image.riscv64Bytes[i]!.toBitVec := by
    have hb : i < Discv5.Model.PrefixEqual.Image.riscv64Bytes.length := by
      simpa [Discv5.Model.PrefixEqual.RISCV64.linkedBytes] using hi
    rw [getElem!_pos Discv5.Model.PrefixEqual.RISCV64.linkedBytes i hi,
      getElem!_pos Discv5.Model.PrefixEqual.Image.riscv64Bytes i hb]
    exact List.getElem_map UInt8.toBitVec
  simpa only [prefixCode, eq] using same.trans loaded

theorem prefix_alignment {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) : (prefixTarget base).toNat % 4 = 0 := by
  have n : (prefixTarget base).toNat = base.toNat - 64 :=
    BitVec.toNat_sub_of_le (by change 64 ≤ base.toNat; have h := entry.codeBelow; omega)
  rw [n]
  have h := entry.alignment
  have low := entry.codeBelow
  omega


theorem prefix_environment {p : Placement} {initial u : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial u)
    (atPC : Discv5.Model.PrefixEqual.RISCV64.pc u = prefixTarget base)
    (loan : ∀ addr, (Discv5.Requirements.PrefixEqual.RISCV64.leftExtent u).Contains addr ∨
      (Discv5.Requirements.PrefixEqual.RISCV64.rightExtent u).Contains addr → InputData p initial addr) :
    Discv5.Model.PrefixEqual.RISCV64.ReplayEnvironment (view p u) u
      (Discv5.Model.PrefixEqual.RISCV64.pc u)
      (Discv5.Requirements.PrefixEqual.RISCV64.leftExtent u)
      (Discv5.Requirements.PrefixEqual.RISCV64.rightExtent u) := by
  rw [atPC]
  constructor
  · exact prefix_boundary entry frame _ _ loan
  · exact prefix_image entry frame
  · exact entry.prefixValid
  · exact prefix_alignment entry


theorem prefix_input_loans {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (i n : Nat) (within : i < slots) (bounded : n ≤ 16) :
    ∀ addr, (⟨slotBase p initial i + 88#64, n⟩ : Region).Contains addr ∨
      (⟨candidateBase initial + 16#64, n⟩ : Region).Contains addr → InputData p initial addr := by
  have valid := entry.tableValid
  have candidate := entry.candidateValid
  unfold slots at within
  unfold slots stride at valid
  have tableNat : (tableBase p initial).toNat = (stateBase p initial).toNat + 0x830 := by
    unfold tableBase
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 0x830 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have inner : (slotBase p initial i).toNat = (stateBase p initial).toNat + 0x830 + i * 448 := by
    unfold slotBase stride
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i * 448 < 2^64),
      tableNat, Nat.mod_eq_of_lt (by omega)]
  have first : (slotBase p initial i + 88#64).toNat =
      (stateBase p initial).toNat + 0x830 + i * 448 + 88 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 88 < 2^64), inner,
      Nat.mod_eq_of_lt (by omega : (stateBase p initial).toNat + 0x830 + i * 448 + 88 < 2^64)]
  have second : (candidateBase initial + 16#64).toNat = (candidateBase initial).toNat + 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have loanBase : (candidateLoan initial).base.toNat = (candidateBase initial).toNat + 8 := by
    unfold candidateLoan
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  intro addr h
  rcases h with h | h
  · apply Or.inr; apply Or.inr; apply Or.inr
    change (tableBase p initial).toNat ≤ addr.toNat ∧ addr.toNat < (tableBase p initial).toNat + slots * stride
    change (slotBase p initial i + 88#64).toNat ≤ addr.toNat ∧ addr.toNat < (slotBase p initial i + 88#64).toNat + n at h
    rw [tableNat, first] at *
    unfold slots stride
    omega
  · apply Or.inr; apply Or.inl
    change (candidateLoan initial).base.toNat ≤ addr.toNat ∧ addr.toNat < (candidateLoan initial).base.toNat + 24
    change (candidateBase initial + 16#64).toNat ≤ addr.toNat ∧ addr.toNat < (candidateBase initial + 16#64).toNat + n at h
    rw [loanBase, second] at *
    omega


theorem prefix_call_loans {p : Placement} {initial u : Machine} {base : Address}
    (entry : Entry p initial base) (i : Nat) (within : i < slots) (plen : Address)
    (bits : plen.toNat ≤ 128)
    (left : u.regs.get? .x10 = some (slotBase p initial i + 88#64))
    (right : u.regs.get? .x11 = some (candidateBase initial + 16#64))
    (count : u.regs.get? .x12 = some plen) :
    ∀ addr, (Discv5.Requirements.PrefixEqual.RISCV64.leftExtent u).Contains addr ∨
      (Discv5.Requirements.PrefixEqual.RISCV64.rightExtent u).Contains addr → InputData p initial addr := by
  have bound : Discv5.Reference.prefixBytes plen.toNat ≤ 16 := by
    unfold Discv5.Reference.prefixBytes
    split <;> omega
  have covered := prefix_input_loans entry i (Discv5.Reference.prefixBytes plen.toNat) within bound
  simpa only [Discv5.Requirements.PrefixEqual.RISCV64.leftExtent,
    Discv5.Requirements.PrefixEqual.RISCV64.rightExtent,
    Discv5.Requirements.PrefixEqual.RISCV64.count, Discv5.Requirements.PrefixEqual.RISCV64.bits,
    Discv5.Model.PrefixEqual.RISCV64.left, Discv5.Model.PrefixEqual.RISCV64.right,
    Discv5.Model.PrefixEqual.RISCV64.remaining, left, right, count, Option.getD_some] using covered


theorem prefix_regions_valid {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (i n : Nat) (within : i < slots) (bounded : n ≤ 16) :
    (⟨slotBase p initial i + 88#64, n⟩ : Region).Valid ∧
      (⟨candidateBase initial + 16#64, n⟩ : Region).Valid := by
  have valid := entry.tableValid
  have candidate := entry.candidateValid
  unfold slots at within
  unfold slots stride at valid
  have tableNat : (tableBase p initial).toNat = (stateBase p initial).toNat + 0x830 := by
    unfold tableBase
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 0x830 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have inner : (slotBase p initial i).toNat = (stateBase p initial).toNat + 0x830 + i * 448 := by
    unfold slotBase stride
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i * 448 < 2^64),
      tableNat, Nat.mod_eq_of_lt (by omega)]
  constructor
  · change (slotBase p initial i + 88#64).toNat + n ≤ 2^64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 88 < 2^64), inner,
      Nat.mod_eq_of_lt (by omega : (stateBase p initial).toNat + 0x830 + i * 448 + 88 < 2^64)]
    omega
  · change (candidateBase initial + 16#64).toNat + n ≤ 2^64
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 16 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
    omega


theorem prefix_call_stack_aligned {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) : (stack initial).base.toNat % 16 = 0 := by
  have n : (stack initial).base.toNat = (stackPointer initial).toNat - 112 :=
    BitVec.toNat_sub_of_le (by change 112 ≤ (stackPointer initial).toNat; exact entry.stackLower)
  rw [n]
  have h := entry.stackAligned
  have low := entry.stackLower
  omega

theorem prefix_call_return_executable {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) : p.executable (sitePC base 64) := by
  apply entry.platform.execGrant _
  apply Or.inl
  have span := body_span entry.callerValid (off := (siteAt 64).offset) (width := 1) (by decide)
  simpa [sitePC] using span 0 (by decide)


theorem prefix_call_return_outside {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) : ∀ site ∈ Discv5.Model.PrefixEqual.RISCV64.sites,
      sitePC base 64 ≠ prefixTarget base + BitVec.ofNat 64 site.offset := by
  intro site member eq
  have bounds := (Discv5.Model.PrefixEqual.RISCV64.site_bounds member).2
  change site.offset + 2 ≤ 60 at bounds
  have valid := entry.callerValid
  change base.toNat + 320 ≤ 2^64 at valid
  have low := entry.codeBelow
  have pre : (prefixTarget base).toNat = base.toNat - 64 :=
    BitVec.toNat_sub_of_le (by change 64 ≤ base.toNat; omega)
  have leftNat : (sitePC base 64).toNat = base.toNat + 186 := by
    change (base + 186#64).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 186 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have rightNat : (prefixTarget base + BitVec.ofNat 64 site.offset).toNat = base.toNat - 64 + site.offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : site.offset < 2^64), pre,
      Nat.mod_eq_of_lt (by omega : base.toNat - 64 + site.offset < 2^64)]
  have same := congrArg BitVec.toNat eq
  rw [leftNat, rightNat] at same
  omega


theorem prefix_child_entry {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 63 s)
    (i : Nat) (within : i < slots) (plen : Address) (bits : plen.toNat ≤ 128)
    (left : s.regs.get? .x10 = some (slotBase p initial i + 88#64))
    (right : s.regs.get? .x11 = some (candidateBase initial + 16#64))
    (count : s.regs.get? .x12 = some plen) :
    Discv5.Requirements.PrefixEqual.RISCV64.Entry (view p (enterPrefix s base)) (enterPrefix s base) := by
  let u := enterPrefix s base
  have call := invoke_prefix entry cursor
  have pc : u.regs.get? .PC = some (prefixTarget base) := call.2.2.1
  have link : u.regs.get? .x1 = some (sitePC base 64) := call.2.2.2.1
  have sp : u.regs.get? .x2 = some (stack initial).base := call.2.2.2.2.1
  have l : u.regs.get? .x10 = some (slotBase p initial i + 88#64) := by
    exact written_read _ _ (by decide) (by decide) (by decide) left
  have r : u.regs.get? .x11 = some (candidateBase initial + 16#64) := by
    exact written_read _ _ (by decide) (by decide) (by decide) right
  have c : u.regs.get? .x12 = some plen := by
    exact written_read _ _ (by decide) (by decide) (by decide) count
  have knownPC : Discv5.Model.PrefixEqual.RISCV64.pc u = prefixTarget base := by
    simp [Discv5.Model.PrefixEqual.RISCV64.pc, pc]
  have covered := prefix_call_loans entry i within plen bits l r c
  have env := prefix_environment entry call.2.1 knownPC covered
  have bound : Discv5.Reference.prefixBytes plen.toNat ≤ 16 := by
    unfold Discv5.Reference.prefixBytes
    split <;> omega
  have valid := prefix_regions_valid entry i (Discv5.Reference.prefixBytes plen.toNat) within bound
  change Discv5.Requirements.PrefixEqual.RISCV64.Entry (view p u) u
  constructor
  · exact env
  · simp [Discv5.Model.PrefixEqual.RISCV64.pc, pc]
  · simp [Discv5.Model.PrefixEqual.RISCV64.left, l]
  · simp [Discv5.Model.PrefixEqual.RISCV64.right, r]
  · simp [Discv5.Model.PrefixEqual.RISCV64.remaining, c]
  · simp [Discv5.Model.PrefixEqual.RISCV64.link, link]
  · simpa [Discv5.Requirements.PrefixEqual.RISCV64.leftExtent,
      Discv5.Requirements.PrefixEqual.RISCV64.count, Discv5.Requirements.PrefixEqual.RISCV64.bits,
      Discv5.Model.PrefixEqual.RISCV64.left, Discv5.Model.PrefixEqual.RISCV64.remaining, l, c] using valid.1
  · simpa [Discv5.Requirements.PrefixEqual.RISCV64.rightExtent,
      Discv5.Requirements.PrefixEqual.RISCV64.count, Discv5.Requirements.PrefixEqual.RISCV64.bits,
      Discv5.Model.PrefixEqual.RISCV64.right, Discv5.Model.PrefixEqual.RISCV64.remaining, r, c] using valid.2
  · exact ⟨_, sp, prefix_call_stack_aligned entry⟩
  · simpa [Discv5.Model.PrefixEqual.RISCV64.link, link] using site_even entry 64
  · simpa [Discv5.Model.PrefixEqual.RISCV64.link, link, view] using prefix_call_return_executable entry
  · simpa [Discv5.Model.PrefixEqual.RISCV64.link, Discv5.Model.PrefixEqual.RISCV64.pc, link, pc] using prefix_call_return_outside entry


theorem prefix_child_completed {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 63 s)
    (i : Nat) (within : i < slots) (plen : Address) (bits : plen.toNat ≤ 128)
    (left : s.regs.get? .x10 = some (slotBase p initial i + 88#64))
    (right : s.regs.get? .x11 = some (candidateBase initial + 16#64))
    (count : s.regs.get? .x12 = some plen) :
    ∃ final trace,
      Discv5.Requirements.PrefixEqual.RISCV64.Completed (enterPrefix s base) final trace ∧
      Discv5.Model.PrefixEqual.RISCV64.Preserves (enterPrefix s base) final ∧
      final.regs.get? .PC = some (sitePC base 64) ∧
      final.regs.get? .x10 = some (Discv5.Requirements.PrefixEqual.RISCV64.referenceResult
        (view p (enterPrefix s base)) (enterPrefix s base)) := by
  let u := enterPrefix s base
  have child := prefix_child_entry entry cursor i within plen bits left right count
  obtain ⟨⟨final, trace, run, length⟩, bounded⟩ :=
    RISCV64.discv5_prefix_equal.equal.termination (view p u) u child
  have result := RISCV64.discv5_prefix_equal.equal.reference (view p u) u final trace child run
  have abi := RISCV64.discv5_prefix_equal.equal.abi (view p u) u final trace child run
  have call := invoke_prefix entry cursor
  have link : u.regs.get? .x1 = some (sitePC base 64) := call.2.2.2.1
  have returned : final.regs.get? .PC = some (sitePC base 64) := by
    simpa [Discv5.Model.PrefixEqual.RISCV64.link, link] using abi.1
  exact ⟨final, trace, run, abi.2, returned, result⟩


theorem prefix_child_run {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 63 s)
    (i : Nat) (within : i < slots) (plen : Address) (bits : plen.toNat ≤ 128)
    (left : s.regs.get? .x10 = some (slotBase p initial i + 88#64))
    (right : s.regs.get? .x11 = some (candidateBase initial + 16#64))
    (count : s.regs.get? .x12 = some plen) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Cursor p initial base 64 final ∧
      final.regs.get? .x10 = some (Discv5.Requirements.PrefixEqual.RISCV64.referenceResult
        (view p (enterPrefix s base)) (enterPrefix s base)) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        final.regs.get? r = s.regs.get? r := by
  let u := enterPrefix s base
  have call := invoke_prefix entry cursor
  obtain ⟨final, childTrace, run, kept, returned, result⟩ :=
    prefix_child_completed entry cursor i within plen bits left right count
  have childInside : prefixTarget base ≠ returnPC initial := by
    intro same
    have own := address_span entry.prefixValid (off := 0) (width := 1) (by change 0 + 1 ≤ 60; decide) 0 (by decide)
    have code : InputCode base (prefixTarget base) := .inr (.inr (by simpa [prefixCode] using own))
    exact entry.linkApart.1 (same ▸ code)
  have resume : ∃ site ∈ sites, final.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) := by
    exact ⟨siteAt 64, site_mem 64, returned⟩
  have replay : Replay base (returnPC initial) u (childTrace.map Event.prefix) final := by
    simpa using (Replay.prefixCall call.2.2.1 childInside run resume (Replay.done final))
  have frame : Frame p initial final := call.2.1.prefixFrame kept
  have sp : final.regs.get? .x2 = some (stack initial).base :=
    (kept.registers .x2 rfl).trans call.2.2.2.2.1
  have spills : SpillsIntact p initial final := by
    intro j hj k hk
    rw [kept.memory]
    exact call.2.2.2.2.2 j hj k hk
  refine ⟨final, _, call.1.toReplay.append replay, ⟨returned, frame, sp, spills⟩, result, ?_⟩
  intro r untouched notLink
  have notPC : r ≠ .PC := by intro eq; subst r; contradiction
  have notNext : r ≠ .nextPC := by intro eq; subst r; contradiction
  rw [kept.registers r untouched]
  unfold enterPrefix advanceData
  repeat first | rw [read_put_other _ _ _ _ notPC] | rw [read_put_other _ _ _ _ notNext] |
    rw [read_put_other _ _ _ _ notLink]


theorem prefix_child_result {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 63 s)
    (i : Nat) (within : i < slots) (plen : Address) (bits : plen.toNat ≤ 128)
    (left : s.regs.get? .x10 = some (slotBase p initial i + 88#64))
    (right : s.regs.get? .x11 = some (candidateBase initial + 16#64))
    (count : s.regs.get? .x12 = some plen) :
    Discv5.Requirements.PrefixEqual.RISCV64.referenceResult (view p (enterPrefix s base)) (enterPrefix s base) =
      Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat := by
  let u := enterPrefix s base
  have l : u.regs.get? .x10 = some (slotBase p initial i + 88#64) :=
    written_read _ _ (by decide) (by decide) (by decide) left
  have r : u.regs.get? .x11 = some (candidateBase initial + 16#64) :=
    written_read _ _ (by decide) (by decide) (by decide) right
  have c : u.regs.get? .x12 = some plen := written_read _ _ (by decide) (by decide) (by decide) count
  have frame := (invoke_prefix entry cursor).2.1
  have bound : Discv5.Reference.prefixBytes plen.toNat ≤ 16 := by
    unfold Discv5.Reference.prefixBytes
    split <;> omega
  change Discv5.Reference.prefixEqual
    (fun j => (view p u).byteAt (Discv5.Model.PrefixEqual.RISCV64.left u + BitVec.ofNat 64 j))
    (fun j => (view p u).byteAt (Discv5.Model.PrefixEqual.RISCV64.right u + BitVec.ofNat 64 j))
    (Discv5.Requirements.PrefixEqual.RISCV64.bits u) = _
  simp only [Discv5.Model.PrefixEqual.RISCV64.left, Discv5.Model.PrefixEqual.RISCV64.right,
    Discv5.Requirements.PrefixEqual.RISCV64.bits, Discv5.Model.PrefixEqual.RISCV64.remaining,
    l, r, c, Option.getD_some]
  apply prefix_agrees
  · intro j hj
    have fit : j < 16 := by omega
    change (view p u).byteAt (slotBase p initial i + 88#64 + BitVec.ofNat 64 j) =
      (endpoint (view p initial) (slotBase p initial i + 72#64)).byte j
    rw [endpoint_byte _ _ _ fit]
    have same : slotBase p initial i + 72#64 + 16#64 = slotBase p initial i + 88#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [same]
    have loan := slot_input entry i 88 16 within (by decide) j fit
    exact input_unchanged entry frame loan
  · intro j hj
    have fit : j < 16 := by omega
    change (view p u).byteAt (candidateBase initial + 16#64 + BitVec.ofNat 64 j) =
      (endpoint (view p initial) (candidateBase initial)).byte j
    rw [endpoint_byte _ _ _ fit]
    have span := address_span (candidate_loan_valid entry) (off := 8) (width := 16)
      (by change 8 + 16 ≤ 24; decide) j fit
    have loan : InputData p initial (candidateBase initial + 16#64 + BitVec.ofNat 64 j) := by
      apply Or.inr; apply Or.inl
      simpa [candidateLoan, BitVec.add_assoc] using span
    exact input_unchanged entry frame loan

theorem prefix_from_slot {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 60 s)
    (i : Nat) (within : i < slots) (plen : Address) (bits : plen.toNat ≤ 128)
    (slot : s.regs.get? .x20 = some (slotBase p initial i))
    (candidate : s.regs.get? .x9 = some (candidateBase initial))
    (prefixLength : s.regs.get? .x24 = some plen) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Cursor p initial base 64 final ∧
      final.regs.get? .x10 = some (Discv5.Reference.prefixEqual
        (Discv5.IPFits.RISCV64.slot p initial i).endpoint.byte
        (Discv5.IPFits.RISCV64.candidate p initial).byte plen.toNat) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        final.regs.get? r = s.regs.get? r := by
  obtain ⟨called, prepTrace, prep, atCall, left, right, count, preserved⟩ :=
    prefix_arguments entry cursor _ _ _ slot candidate prefixLength
  obtain ⟨final, trace, run, resume, result, kept⟩ :=
    prefix_child_run entry atCall i within plen bits left right count
  have reference := prefix_child_result entry atCall i within plen bits left right count
  rw [reference] at result
  refine ⟨final, _, prep.toReplay.append run, resume, result, ?_⟩
  intro r hw h1
  have hp : r ≠ .PC := by intro eq; subst r; contradiction
  have hn : r ≠ .nextPC := by intro eq; subst r; contradiction
  have h10 : r ≠ .x10 := by intro eq; subst r; contradiction
  have h11 : r ≠ .x11 := by intro eq; subst r; contradiction
  have h12 : r ≠ .x12 := by intro eq; subst r; contradiction
  exact (kept r hw h1).trans (preserved r hp hn h10 h11 h12)




theorem prefix_mismatch_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 60 s)
    (i : Nat) (within : i < slots) (plen count : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i))
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (prefixReg : s.regs.get? .x24 = some plen) (countReg : s.regs.get? .x21 = some count)
    (different : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat = 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      final.regs.get? .x22 = s.regs.get? .x22 ∧ final.regs.get? .x23 = s.regs.get? .x23 ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x20 → r ≠ .x21 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, trace, called, atReturn, result, kept⟩ :=
    prefix_from_slot entry cursor i within plen bits slotReg candidateReg prefixReg
  rw [different] at result
  have gate := prefix_result_gate entry atReturn 0#64 result
  let v := advance u (sitePC base 77)
  have hp : v.regs.get? .x20 = some (slotBase p initial i) := by
    unfold v advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact (kept .x20 rfl (by decide)).trans slotReg
  have hc : v.regs.get? .x21 = some count := by
    unfold v advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact (kept .x21 rfl (by decide)).trans countReg
  obtain ⟨w, tail, run, atEnd, hp', hc', preserved⟩ := scan_advance entry gate.2 _ _ hp hc
  let z := advance w (sitePC base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54))
  have last := scan_repeat_gate entry atEnd _ hc'
  refine ⟨z, _, called.append (gate.1.toReplay.append (run.toReplay.append last.1.toReplay)), last.2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hp'
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact hc'
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [preserved .x22 (by decide) (by decide) (by decide) (by decide)]
    unfold advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact kept .x22 rfl (by decide)
  · unfold z advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [preserved .x23 (by decide) (by decide) (by decide) (by decide)]
    unfold advance
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact kept .x23 rfl (by decide)
  · intro r hw h1 h20 h21
    have hpc : r ≠ .PC := by intro eq; subst r; contradiction
    have hn : r ≠ .nextPC := by intro eq; subst r; contradiction
    unfold z advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    rw [preserved r hpc hn h20 h21]
    unfold advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    exact kept r hw h1


theorem prefix_match_enabled_from_slot {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 60 s)
    (i : Nat) (within : i < slots) (plen total bucketCount bucket count : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i))
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (prefixReg : s.regs.get? .x24 = some plen) (countReg : s.regs.get? .x21 = some count)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket)
    (same : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat ≠ 0#64)
    (enabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      final.regs.get? .x22 = some (total + 1#64) ∧
      final.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x5 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
        final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, called, atReturn, result, kept⟩ :=
    prefix_from_slot entry cursor i within plen bits slotReg candidateReg prefixReg
  have hs := (kept .x25 rfl (by decide)).trans state
  have hp := (kept .x20 rfl (by decide)).trans slotReg
  have ht := (kept .x22 rfl (by decide)).trans totalReg
  have hb := (kept .x23 rfl (by decide)).trans bucketReg
  have hw := (kept .x18 rfl (by decide)).trans wanted
  have hc := (kept .x21 rfl (by decide)).trans countReg
  obtain ⟨t, tail, run, atNext, hp', hc', ht', hb', preserved⟩ :=
    prefix_match_enabled_round entry atReturn i within total bucketCount bucket count _ result same hs enabled hp ht hb hw hc
  refine ⟨t, _, called.append run.toReplay, atNext, hp', hc', ht', hb', ?_⟩
  intro r hw h1 h5 h17 h20 h21 h22 h23
  have hpc : r ≠ .PC := by intro eq; subst r; contradiction
  have hn : r ≠ .nextPC := by intro eq; subst r; contradiction
  exact (preserved r hpc hn h5 h17 h20 h21 h22 h23).trans (kept r hw h1)


set_option maxRecDepth 4096 in
theorem active_prefix_match_enabled_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (plen total bucketCount bucket count excluded : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (prefixReg : s.regs.get? .x24 = some plen) (countReg : s.regs.get? .x21 = some count)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8)
    (different : slotBase p initial i ≠ excluded)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (same : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat ≠ 0#64)
    (enabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 ≠ 0#64) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      final.regs.get? .x22 = some (total + 1#64) ∧
      final.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x5 → r ≠ .x6 → r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 →
        final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atPrefix, kept⟩ := active_family_match_to_prefix entry cursor i within excluded slotReg excludedReg candidateReg active different familySame
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide)).trans slotReg
  have hcand := (kept .x9 (by decide) (by decide) (by decide) (by decide)).trans candidateReg
  have hplen := (kept .x24 (by decide) (by decide) (by decide) (by decide)).trans prefixReg
  have hc := (kept .x21 (by decide) (by decide) (by decide) (by decide)).trans countReg
  have hs := (kept .x25 (by decide) (by decide) (by decide) (by decide)).trans state
  have ht := (kept .x22 (by decide) (by decide) (by decide) (by decide)).trans totalReg
  have hb := (kept .x23 (by decide) (by decide) (by decide) (by decide)).trans bucketReg
  have hw := (kept .x18 (by decide) (by decide) (by decide) (by decide)).trans wanted
  obtain ⟨t, tail, run', atNext, hp', hc', ht', hb', kept'⟩ :=
    prefix_match_enabled_from_slot entry atPrefix i within plen total bucketCount bucket count bits hp hcand hplen hc hs ht hb hw same enabled
  refine ⟨t, _, run.toReplay.append run', atNext, hp', hc', ht', hb', ?_⟩
  intro r hwritable h1 h5 h6 h17 h20 h21 h22 h23
  have hpc : r ≠ .PC := by intro eq; subst r; cases hwritable
  have hn : r ≠ .nextPC := by intro eq; subst r; cases hwritable
  exact (kept' r hwritable h1 h5 h17 h20 h21 h22 h23).trans (kept r hpc hn h5 h6)


set_option maxRecDepth 4096 in
theorem active_prefix_mismatch_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (plen count excluded : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (prefixReg : s.regs.get? .x24 = some plen) (countReg : s.regs.get? .x21 = some count)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8)
    (different : slotBase p initial i ≠ excluded)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (differentPrefix : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat = 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x5 → r ≠ .x6 → r ≠ .x20 → r ≠ .x21 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atPrefix, kept⟩ := active_family_match_to_prefix entry cursor i within excluded slotReg excludedReg candidateReg active different familySame
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide)).trans slotReg
  have hcand := (kept .x9 (by decide) (by decide) (by decide) (by decide)).trans candidateReg
  have hplen := (kept .x24 (by decide) (by decide) (by decide) (by decide)).trans prefixReg
  have hc := (kept .x21 (by decide) (by decide) (by decide) (by decide)).trans countReg
  obtain ⟨t, tail, run', atNext, hp', hc', _, _, kept'⟩ :=
    prefix_mismatch_round entry atPrefix i within plen count bits hp hcand hplen hc differentPrefix
  refine ⟨t, _, run.toReplay.append run', atNext, hp', hc', ?_⟩
  intro r hw h1 h5 h6 h20 h21
  have hpc : r ≠ .PC := by intro eq; subst r; cases hw
  have hn : r ≠ .nextPC := by intro eq; subst r; cases hw
  exact (kept' r hw h1 h20 h21).trans (kept r hpc hn h5 h6)

end Discv5.IPFits.RISCV64
