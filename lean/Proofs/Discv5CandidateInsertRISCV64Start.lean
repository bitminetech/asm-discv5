import Proofs.Discv5CandidateInsertRISCV64Data

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view word_regs savedGpr)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem pushed_input (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (sp : r ≠ .x2) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    unfold pushState Discv5.Bucket.RISCV64.pushState Discv5.Bucket.RISCV64.allocation
    simp only [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next, read_put_other _ _ _ _ sp]
  | succ n ih =>
    simp only [pushState, Discv5.Bucket.RISCV64.pushState, read_put_other _ _ _ _ pc,
      word_regs, read_put_other _ _ _ _ next]
    exact ih

theorem mappedBytes_congr_at {m n : LinuxMapping} (a : Address) (width : Nat)
    (same : ∀ j < width, m.byteAt (a + BitVec.ofNat 64 j) = n.byteAt (a + BitVec.ofNat 64 j)) :
    mappedBytes m a width = mappedBytes n a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have first : m.byteAt a = n.byteAt a := by
      simpa only [BitVec.add_zero] using same 0 (by omega)
    cases width with
    | zero => exact first
    | succ width =>
      have rest := ih (a + 1#64) (fun j hj => by
        rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (1 + j) from address_offset a 1 j]
        exact same (1 + j) (by omega))
      change (mappedBytes m (a + 1#64) (width + 1) ++ m.byteAt a) =
        (mappedBytes n (a + 1#64) (width + 1) ++ n.byteAt a)
      rw [rest, first]

theorem compare_setup {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ Cursor p s base 21 t ∧
      t.regs.get? .x9 = some (lookup s) ∧ t.regs.get? .x18 = some (node s) ∧
      t.regs.get? .x10 = some (localId p s) ∧ t.regs.get? .x11 = some (node s) ∧
      t.regs.get? .x12 = some 32 ∧ t.mem = (spillMemory p s 13).mem ∧
      (∀ i < 13, ∃ value, savedGpr t i = some value) := by
  obtain ⟨trace, start⟩ := spills entry 13 (by decide)
  let u := pushState p s base 13
  have c : Cursor p s base 14 u :=
    ⟨prologue_frame entry 13 (by decide), Discv5.Bucket.RISCV64.push_pc p s base 13, Discv5.Bucket.RISCV64.push_sp p s base 13⟩
  have reg10 : u.regs.get? .x10 = some (scratch s) :=
    (pushed_input p s base 13 .x10 (by decide) (by decide) (by decide)).trans entry.contextReg
  have reg11 : u.regs.get? .x11 = some (lookup s) :=
    (pushed_input p s base 13 .x11 (by decide) (by decide) (by decide)).trans entry.lookupReg
  have reg12 : u.regs.get? .x12 = some (node s) :=
    (pushed_input p s base 13 .x12 (by decide) (by decide) (by decide)).trans entry.nodeReg
  obtain ⟨a, ca⟩ := c.moveAt (j := (15 : SiteIndex)) entry .x26 .x10 (scratch s)
    (by simpa [prepared, Gpr.read, read_put_other] using reg10) rfl rfl
  obtain ⟨b, cb⟩ := ca.moveAt (j := (16 : SiteIndex)) entry .x9 .x11 (lookup s)
    (by simpa [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using reg11) rfl rfl
  obtain ⟨d, cd⟩ := cb.moveAt (j := (17 : SiteIndex)) entry .x18 .x12 (node s)
    (by simpa [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using reg12) rfl rfl
  have byte (k : Nat) (fit : k < 8) : (contextLoan s).Contains (context s + BitVec.ofNat 64 k) := by
    have valid : (contextLoan s).Valid := by
      change (scratch s + 8#64).toNat + 8 ≤ 2^64
      have bound := entry.contextValid
      rw [BitVec.toNat_add, show (8#64).toNat = 8 by rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    exact offset_in_region valid fit
  obtain ⟨e, ce⟩ := cd.loadAt (j := (18 : SiteIndex)) entry .x26 .x5 (scratch s) 8
    (by simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put])
    (fun k fit => .inl (byte k fit)) entry.contextAligned rfl rfl
  let at15 := writeAdvance base 14 u .x26 (scratch s) (sitePC base 15)
  let at16 := writeAdvance base 15 at15 .x9 (lookup s) (sitePC base 16)
  let at17 := writeAdvance base 16 at16 .x18 (node s) (sitePC base 17)
  have contextValue : mappedBytes (view p at17) (context s) 8 = mappedBytes (view p s) (context s) 8 := by
    apply mappedBytes_congr_at
    intro k fit
    exact cd.frame.inputByte entry (.inl (byte k fit)) (fun w => (entry.stableSeparate _ w).1 (byte k fit))
  obtain ⟨f, cf⟩ := ce.addAt (j := (19 : SiteIndex)) entry .x10 .x5 (mappedBytes (view p s) (context s) 8) 72
    (by
      simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
      exact congrArg some (contextValue)) rfl rfl
  obtain ⟨g, cg⟩ := cf.moveAt (j := (20 : SiteIndex)) entry .x11 .x18 (node s)
    (by simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]) rfl rfl
  obtain ⟨h, ch⟩ := cg.addAt (j := (21 : SiteIndex)) entry .x12 .zero 0 32 rfl rfl rfl
  refine ⟨_, _, ((((((start.append a).append b).append d).append e).append f).append g).append h, ch,
    ?_, ?_, ?_, ?_, ?_, Discv5.Bucket.RISCV64.push_mem p s base 13, ?_⟩
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [localId, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · intro i fit
    obtain ⟨value, saved⟩ := entry.saved i fit
    have previous := (Discv5.Bucket.RISCV64.saved_values_equal p s base 13 i).trans saved
    match i with
    | 2 | 3 | 11 =>
      simp [savedGpr, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
    | 0 | 1 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 =>
      exact ⟨value, by simpa [savedGpr, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put] using previous⟩
    | _ + 13 => omega


theorem compare_setup_count {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ Cursor p s base 21 t ∧
      t.regs.get? .x9 = some (lookup s) ∧ t.regs.get? .x18 = some (node s) ∧
      t.regs.get? .x10 = some (localId p s) ∧ t.regs.get? .x11 = some (node s) ∧
      t.regs.get? .x12 = some 32 ∧ t.mem = (spillMemory p s 13).mem ∧
      (∀ i < 13, ∃ value, savedGpr t i = some value) ∧ trace.length = 21 := by
  obtain ⟨trace, start, traceLength⟩ := spills_count entry 13 (by decide)
  let u := pushState p s base 13
  have c : Cursor p s base 14 u :=
    ⟨prologue_frame entry 13 (by decide), Discv5.Bucket.RISCV64.push_pc p s base 13, Discv5.Bucket.RISCV64.push_sp p s base 13⟩
  have reg10 : u.regs.get? .x10 = some (scratch s) :=
    (pushed_input p s base 13 .x10 (by decide) (by decide) (by decide)).trans entry.contextReg
  have reg11 : u.regs.get? .x11 = some (lookup s) :=
    (pushed_input p s base 13 .x11 (by decide) (by decide) (by decide)).trans entry.lookupReg
  have reg12 : u.regs.get? .x12 = some (node s) :=
    (pushed_input p s base 13 .x12 (by decide) (by decide) (by decide)).trans entry.nodeReg
  obtain ⟨a, ca⟩ := c.moveAt (j := (15 : SiteIndex)) entry .x26 .x10 (scratch s)
    (by simpa [prepared, Gpr.read, read_put_other] using reg10) rfl rfl
  obtain ⟨b, cb⟩ := ca.moveAt (j := (16 : SiteIndex)) entry .x9 .x11 (lookup s)
    (by simpa [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using reg11) rfl rfl
  obtain ⟨d, cd⟩ := cb.moveAt (j := (17 : SiteIndex)) entry .x18 .x12 (node s)
    (by simpa [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other] using reg12) rfl rfl
  have byte (k : Nat) (fit : k < 8) : (contextLoan s).Contains (context s + BitVec.ofNat 64 k) := by
    have valid : (contextLoan s).Valid := by
      change (scratch s + 8#64).toNat + 8 ≤ 2^64
      have bound := entry.contextValid
      rw [BitVec.toNat_add, show (8#64).toNat = 8 by rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    exact offset_in_region valid fit
  obtain ⟨e, ce⟩ := cd.loadAt (j := (18 : SiteIndex)) entry .x26 .x5 (scratch s) 8
    (by simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put])
    (fun k fit => .inl (byte k fit)) entry.contextAligned rfl rfl
  let at15 := writeAdvance base 14 u .x26 (scratch s) (sitePC base 15)
  let at16 := writeAdvance base 15 at15 .x9 (lookup s) (sitePC base 16)
  let at17 := writeAdvance base 16 at16 .x18 (node s) (sitePC base 17)
  have contextValue : mappedBytes (view p at17) (context s) 8 = mappedBytes (view p s) (context s) 8 := by
    apply mappedBytes_congr_at
    intro k fit
    exact cd.frame.inputByte entry (.inl (byte k fit)) (fun w => (entry.stableSeparate _ w).1 (byte k fit))
  obtain ⟨f, cf⟩ := ce.addAt (j := (19 : SiteIndex)) entry .x10 .x5 (mappedBytes (view p s) (context s) 8) 72
    (by
      simp (config := {decide := true}) only [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
      exact congrArg some (contextValue)) rfl rfl
  obtain ⟨g, cg⟩ := cf.moveAt (j := (20 : SiteIndex)) entry .x11 .x18 (node s)
    (by simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]) rfl rfl
  obtain ⟨h, ch⟩ := cg.addAt (j := (21 : SiteIndex)) entry .x12 .zero 0 32 rfl rfl rfl
  refine ⟨_, _, ((((((start.append a).append b).append d).append e).append f).append g).append h, ch,
    ?_, ?_, ?_, ?_, ?_, Discv5.Bucket.RISCV64.push_mem p s base 13, ?_, ?_⟩
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [localId, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · simp [prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
  · intro i fit
    obtain ⟨value, saved⟩ := entry.saved i fit
    have previous := (Discv5.Bucket.RISCV64.saved_values_equal p s base 13 i).trans saved
    match i with
    | 2 | 3 | 11 =>
      simp [savedGpr, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put]
    | 0 | 1 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 =>
      exact ⟨value, by simpa [savedGpr, prepared, writeAdvance, Gpr.read, Gpr.write, read_put_other, read_put] using previous⟩
    | _ + 13 => omega

  · simp [List.length_append, traceLength]

end Discv5.CandidateInsert.RISCV64
