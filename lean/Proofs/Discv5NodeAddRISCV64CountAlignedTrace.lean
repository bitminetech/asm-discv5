import Equal.Discv5NodeCountRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Reference.NodeCount
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.Model.NodeCount.RISCV64 Discv5.Requirements.NodeCount.RISCV64

section
set_option maxHeartbeats 2000000

private def expectedTrace (mapping : LinuxMapping) (s : Machine) : List Observation :=
  startTrace s ++ scanTrace (pc s) (tableBase mapping s) (slotAt mapping (tableBase mapping s))
    (bucket s) (kind s) 0 slots ++ noReads (pc s) [25, 26, 27]

private theorem slot_nonzero {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s) (i : Nat) (inside : i < slots) :
    slotAddress (tableBase mapping s) i ≠ 0#64 := by
  have valid := entry.tableValid
  change (tableBase mapping s).toNat + slots * slotSize ≤ 2^64 at valid
  have positive : 0 < (tableBase mapping s).toNat := by
    apply Nat.pos_of_ne_zero
    intro zero
    exact entry.tableNonzero (BitVec.eq_of_toNat_eq zero)
  intro zero
  have address := congrArg BitVec.toNat zero
  unfold slotAddress slotSize at address
  unfold slotSize slots at valid
  unfold slots at inside
  have offsetFits : 448 * i < 2 ^ 64 := by omega
  have sumFits : (tableBase mapping s).toNat + 448 * i < 2 ^ 64 := by omega
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add,
    Nat.mod_eq_of_lt offsetFits, Nat.mod_eq_of_lt sumFits] at address
  omega

private theorem contextSpan {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s) :
    Span (scratchExtent s) (scratchRead s) 8 := by
  intro i inside
  change (scratchExtent s).Contains (scratch s + 8#64 + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  exact region_contains_offset _ entry.scratchValid (8 + i) (by change 8 + i < 16; omega)

private theorem slotSpan {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s)
    (i offset width : Nat) (inside : i < slots) (within : offset + width ≤ slotSize) :
    Span (tableExtent mapping s)
      (slotAddress (tableBase mapping s) i + BitVec.ofNat 64 offset) width := by
  intro j jIn
  simp only [slotAddress, slotSize, BitVec.add_assoc]
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  apply region_contains_offset _ entry.tableValid
  change 448 * i + (offset + j) < 442 * 448
  have index : i < 442 := inside
  have widthBound : offset + width ≤ 448 := within
  omega

private theorem stamp_align {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s) (i : Nat) :
    (slotAddress (tableBase mapping s) i + 120#64).toNat % 8 = 0 := by
  have aligned := entry.tableAligned
  simp only [slotAddress, slotSize, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem count_canonical {mapping : LinuxMapping} {s : Machine} (entry : Entry mapping s) :
    ∃ final, Completed s final (expectedTrace mapping s) := by
  have start : Cursor s (pc s) 0 s := by
    refine ⟨?_, Preserves.refl _⟩
    change s.regs.get? .PC = some (pc s + 0#64)
    rw [BitVec.add_zero]
    exact entry.atPC
  obtain ⟨_, introRun, introCursor, introRegs⟩ :=
    prologue entry.environment start entry.scratchRegister entry.bucketRegister entry.kindRegister
      (.inl (contextSpan entry)) entry.scratchAligned
  have lease : TableLease (scratchExtent s) (tableExtent mapping s) (tableBase mapping s) :=
    ⟨fun i inside => .inr (slotSpan entry i 104 1 inside (by decide)),
      fun i inside => .inr (slotSpan entry i 105 1 inside (by decide)),
      fun i inside => ⟨.inr (slotSpan entry i 120 8 inside (by decide)), stamp_align entry i⟩,
      slot_nonzero entry⟩
  obtain ⟨_, scan, scanCursor, scanRegs⟩ :=
    scan_to_end entry.environment 0 slots rfl introCursor lease introRegs
  obtain ⟨final, ending, returned, _, _, _⟩ :=
    epilogue entry.environment scanCursor scanRegs entry.returnRegister entry.returnAligned
  exact ⟨final, ((introRun.trans scan).trans ending).raw, returned⟩

theorem count_aligned_trace {mapping : LinuxMapping} {s t : Machine} {trace : List Observation}
    (entry : Entry mapping s) (done : Completed s t trace) {e : Observation} (present : e ∈ trace)
    {a : Address} (read : e.data = some (a,8)) : a.toNat % 8 = 0 := by
  obtain ⟨u,canonical⟩ := count_canonical entry
  have samePublic : PublicEq mapping mapping s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  have same := RISCV64.discv5_node_count.equal.publicTrace _ _ _ _ _ _ _ _ entry entry samePublic done canonical
  have found : (a,8) ∈ (expectedTrace mapping s).filterMap Observation.data :=
    List.mem_filterMap.mpr ⟨e,same ▸ present,read⟩
  simp only [expectedTrace, List.filterMap_append, List.append_nil, startTrace, observationAt,
    List.filterMap_cons, noReads_empty, List.mem_append, List.mem_singleton] at found
  rcases found with context | data
  · have sameAddress : a = scratchRead s := congrArg Prod.fst context
    rw [sameAddress]
    exact entry.scratchAligned
  · obtain ⟨i, _, mark | label | age⟩ :=
      scanTrace_reads (pc s) (tableBase mapping s) (slotAt mapping (tableBase mapping s))
        (bucket s) (kind s) 0 slots (by simp) (a,8) data
    · have impossible : (8 : Nat) = 1 := congrArg Prod.snd mark
      omega
    · have impossible : (8 : Nat) = 1 := congrArg Prod.snd label
      omega
    · have sameAddress : a = slotAddress (tableBase mapping s) i + 120#64 := congrArg Prod.fst age
      rw [sameAddress]
      exact stamp_align entry i

end

end Discv5.NodeAdd.RISCV64
