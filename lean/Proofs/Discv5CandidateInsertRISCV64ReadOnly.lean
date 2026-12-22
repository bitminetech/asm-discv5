import Proofs.Discv5CandidateInsertRISCV64Child
import Proofs.Discv5ByteEqualRISCV64Fetch
import Proofs.Discv5CloserRISCV64Fetch

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 3000000

private def calleeDistance : Callee → Nat
  | .equal => 10224
  | .find => 176
  | .closer => 64
  | .copy => 10272

theorem child_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (callee : Callee) : (childPC base callee).toNat = base.toNat - calleeDistance callee := by
  have expression : childPC base callee = base - BitVec.ofNat 64 (calleeDistance callee) := by
    cases callee <;> rw [BitVec.sub_eq_add_neg] <;> rfl
  have small : calleeDistance callee ≤ 10272 := by cases callee <;> decide
  have nat : (BitVec.ofNat 64 (calleeDistance callee)).toNat = calleeDistance callee := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [expression, BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, nat]
    exact Nat.le_trans small entry.calleeBelow), nat]

theorem child_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (callee : Callee) : (childPC base callee).toNat % 4 = 0 := by
  rw [child_nat entry]
  have aligned := entry.alignment
  cases callee <;> simp only [calleeDistance] <;> omega

theorem child_halfword {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (callee : Callee) : Sail.BitVec.access (childPC base callee) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  have := child_aligned entry callee
  omega

theorem resume_inside {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {offset : Nat} {callee : Callee} (linked : (offset, callee) ∈ calls) :
    (code base).Contains (resumePC base offset) := by
  have fits : ∀ item ∈ calls, item.1 + 4 < executableExtent := by decide +kernel
  exact offset_in_region (entry.textValid _ (code_listed base)) (fits _ linked)

theorem resume_halfword {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {offset : Nat} {callee : Callee} (linked : (offset, callee) ∈ calls) :
    Sail.BitVec.access (resumePC base offset) 0 = 0#1 := by
  have fits : ∀ item ∈ calls, item.1 + 4 < executableExtent ∧ (item.1 + 4) % 2 = 0 := by decide +kernel
  obtain ⟨inside, even⟩ := fits _ linked
  have bound : base.toNat + executableExtent ≤ 2^64 := entry.textValid _ (code_listed base)
  apply halfword_aligned_of_toNat
  unfold resumePC
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset + 4 < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat + (offset+4) < 2^64)]
  have := entry.alignment
  omega

theorem code_disjoint {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (callee : Callee) : (code base).Disjoint (childCode base callee) := by
  have pairs := List.pairwise_cons.mp entry.textDisjoint
  exact pairs.1 _ (List.mem_map.mpr ⟨callee, by cases callee <;> decide, rfl⟩)

theorem resume_outside_child {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) {offset : Nat} {callee : Callee} (linked : (offset, callee) ∈ calls) :
    ¬(childCode base callee).Contains (resumePC base offset) :=
  code_disjoint entry callee _ (resume_inside entry linked)

theorem child_loaded {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) (callee : Callee) :
    ImageLoaded p t (childPC base callee) (childImage callee) := by
  intro i fit
  have extent : (childImage callee).length ≤ (childCode base callee).size := by
    cases callee <;> simp only [childCode, childImage] <;> decide +kernel
  have hi : i < (childCode base callee).size := by omega
  have known : InputCode base (childPC base callee + BitVec.ofNat 64 i) :=
    ⟨childCode base callee, child_code_listed base callee,
      offset_in_region (entry.textValid _ (child_code_listed base callee)) hi⟩
  rw [code_byte_preserved entry frame known, entry.calleeLoaded callee i fit]

private theorem equal_keep (r : Register) (stays : writableRegister r = false) :
    Discv5.Model.ByteEqual.RISCV64.writable r = false := by
  cases r <;> first | rfl | contradiction

private theorem closer_keep (r : Register) (stays : writableRegister r = false) :
    Discv5.Model.Closer.RISCV64.writable r = false := by
  cases r <;> first | rfl | contradiction

private theorem frame_readonly {p : Placement} {s before after : Machine}
    (frame : Frame p s before) (preserved : Kept before after) (same : after.mem = before.mem)
    (a3 : after.regs.get? .x13 = before.regs.get? .x13)
    (a4 : after.regs.get? .x14 = before.regs.get? .x14) :
    Frame p s after := by
  refine ⟨⟨frame.stable.1.trans preserved, frame.stable.2.trans (RAMFrame.same same)⟩, ?_,a3.trans frame.a3,a4.trans frame.a4⟩
  intro a out
  rw [same]
  exact frame.outside a out

theorem frame_equal {p : Placement} {s before after : Machine} (frame : Frame p s before)
    (preserved : Discv5.Model.ByteEqual.RISCV64.Preserves before after) : Frame p s after :=
  frame_readonly frame ⟨fun r stays => preserved.registers r (equal_keep r stays), preserved.tags,
    preserved.output, preserved.counter, preserved.choice⟩ preserved.memory
    (preserved.registers .x13 rfl) (preserved.registers .x14 rfl)

theorem frame_closer {p : Placement} {s before after : Machine} (frame : Frame p s before)
    (preserved : Discv5.Model.Closer.RISCV64.Preserves before after) : Frame p s after :=
  frame_readonly frame ⟨fun r stays => preserved.registers r (closer_keep r stays), preserved.tags,
    preserved.output, preserved.counter, preserved.choice⟩ preserved.memory
    (preserved.registers .x13 rfl) (preserved.registers .x14 rfl)

open Discv5.Model.ByteEqual.RISCV64 in
theorem equal_entry {p : Placement} {s t : Machine} {base a b : Address}
    (entry : Entry p s base) (frame : Frame p s t)
    (pcValue : t.regs.get? .PC = some (childPC base .equal))
    (leftArg : t.regs.get? .x10 = some a) (rightArg : t.regs.get? .x11 = some b)
    (lengthArg : t.regs.get? .x12 = some 32#64) (returnArg : t.regs.get? .x1 = some (resumePC base 48))
    (stack : ∃ sp, t.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0)
    (leftFit : (⟨a, 32⟩ : Region).Valid) (rightFit : (⟨b, 32⟩ : Region).Valid)
    (loans : ∀ address, (⟨a, 32⟩ : Region).Contains address ∨ (⟨b, 32⟩ : Region).Contains address →
      Readable p s address) : Discv5.Requirements.ByteEqual.RISCV64.Entry (view p t) t := by
  let target := childPC base .equal
  have start : pc t = target := by simp [pc, pcValue, target]
  have back : Discv5.Model.ByteEqual.RISCV64.link t = resumePC base 48 := by
    simp [Discv5.Model.ByteEqual.RISCV64.link, returnArg]
  have left : Discv5.Requirements.ByteEqual.RISCV64.leftExtent t = ⟨a, 32⟩ := by
    simp [Discv5.Requirements.ByteEqual.RISCV64.leftExtent, Discv5.Requirements.ByteEqual.RISCV64.count,
      Discv5.Model.ByteEqual.RISCV64.left, remaining, leftArg, lengthArg]
  have right : Discv5.Requirements.ByteEqual.RISCV64.rightExtent t = ⟨b, 32⟩ := by
    simp [Discv5.Requirements.ByteEqual.RISCV64.rightExtent, Discv5.Requirements.ByteEqual.RISCV64.count,
      Discv5.Model.ByteEqual.RISCV64.right, remaining, rightArg, lengthArg]
  have known : (childCode base .equal).Valid := entry.textValid _ (child_code_listed base .equal)
  have align := child_aligned entry .equal
  have marker : (48, Callee.equal) ∈ calls := by decide +kernel
  refine ⟨?_, start ▸ align, start ▸ pcValue, ?_, ?_, ?_, back ▸ returnArg,
    left.symm ▸ leftFit, right.symm ▸ rightFit, stack, back ▸ resume_halfword entry marker,
    ?_, ?_⟩
  · rw [start, left, right]
    have user : t.regs.get? .cur_privilege = some .User :=
      (frame.stable.1.registers _ rfl).trans entry.platform.user
    have stable (u : Machine) (same : Preserves t u) := (frame_equal frame same).stable
    have loaded : ImageMapped (view p t) target := by
      intro j fit
      have inRange : j < Discv5.Model.ByteEqual.Image.riscv64Bytes.length := by
        simpa only [linkedBytes, List.length_map] using fit
      have h := child_loaded entry frame .equal j inRange
      simpa only [target, childImage, linkedBytes, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem inRange, Option.map_some, Option.getD_some] using h
    refine ⟨⟨user, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, loaded, known, ?_⟩
    · intro u same
      have profile := entry.platform.profile u (stable u same).1
      exact ⟨profile.1, profile.2.1⟩
    · intro u same addr width sizes span _
      have ordinary := entry.platform.fetchRam u (stable u same) addr width sizes
        ⟨childCode base .equal, child_code_listed base .equal, span⟩
      have equalMapping : view p u = view p t := by simp [view, same.memory]
      exact equalMapping ▸ ordinary.ordinary
    · intro u same addr within
      have ordinary := entry.platform.bytesRam u (stable u same) addr (loans addr within)
      have equalMapping : view p u = view p t := by simp [view, same.memory]
      exact equalMapping ▸ ordinary.ordinary
    · intro u same addr within
      exact entry.platform.addressUnmasked u (stable u same) addr (loans addr within)
    · obtain ⟨status, _, reg, mprv, _⟩ := entry.platform.dataProfile t frame.stable
      exact ⟨status, reg, mprv⟩
    · intro u same
      obtain ⟨_, mode, _, _, translate⟩ := entry.platform.dataProfile u (stable u same)
      exact ⟨mode, translate⟩
    · intro address within
      exact (entry.platform.execGrant address ⟨childCode base .equal, child_code_listed base .equal, within⟩).1
    · intro address within
      exact (entry.platform.readGrant address (loans address within)).1
    · change (childPC base .equal).toNat % 2 = 0
      omega
  · simpa [Discv5.Model.ByteEqual.RISCV64.left, leftArg] using leftArg
  · simpa [Discv5.Model.ByteEqual.RISCV64.right, rightArg] using rightArg
  · simpa [remaining, lengthArg] using lengthArg
  · rw [back]
    exact (entry.platform.execGrant _ ⟨code base, code_listed base, resume_inside entry marker⟩).1
  · intro site listed eq
    rw [back, start] at eq
    have bounds := (Discv5.Model.ByteEqual.RISCV64.site_bounds listed).1
    change site.offset + 4 ≤ 36 at bounds
    have inside : (childCode base .equal).Contains (target + BitVec.ofNat 64 site.offset) :=
      offset_in_region known (by change site.offset < 36; omega)
    exact resume_outside_child entry marker (eq.symm ▸ inside)


open Discv5.Model.Closer.RISCV64 in
theorem closer_entry {p : Placement} {s t : Machine} {base a b query : Address}
    (entry : Entry p s base) (frame : Frame p s t)
    (pcValue : t.regs.get? .PC = some (childPC base .closer))
    (leftArg : t.regs.get? .x10 = some a) (rightArg : t.regs.get? .x11 = some b)
    (targetArg : t.regs.get? .x12 = some query) (returnArg : t.regs.get? .x1 = some (resumePC base 92))
    (stack : ∃ sp, t.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0)
    (leftFit : (⟨a, 32⟩ : Region).Valid) (rightFit : (⟨b, 32⟩ : Region).Valid)
    (targetFit : (⟨query, 32⟩ : Region).Valid)
    (loans : ∀ address, (⟨a, 32⟩ : Region).Contains address ∨ (⟨b, 32⟩ : Region).Contains address ∨ (⟨query, 32⟩ : Region).Contains address →
      Readable p s address) : Discv5.Requirements.Closer.RISCV64.Entry (view p t) t := by
  let calleeStart := childPC base .closer
  have start : pc t = calleeStart := by simp [pc, pcValue, calleeStart]
  have back : Discv5.Model.Closer.RISCV64.link t = resumePC base 92 := by
    simp [Discv5.Model.Closer.RISCV64.link, returnArg]
  have left : Discv5.Requirements.Closer.RISCV64.leftExtent t = ⟨a, 32⟩ := by
    simp [Discv5.Requirements.Closer.RISCV64.leftExtent, Discv5.Model.Closer.RISCV64.left, leftArg]
  have right : Discv5.Requirements.Closer.RISCV64.rightExtent t = ⟨b, 32⟩ := by
    simp [Discv5.Requirements.Closer.RISCV64.rightExtent, Discv5.Model.Closer.RISCV64.right, rightArg]
  have third : Discv5.Requirements.Closer.RISCV64.targetExtent t = ⟨query, 32⟩ := by
    simp [Discv5.Requirements.Closer.RISCV64.targetExtent, Discv5.Model.Closer.RISCV64.target, targetArg]
  have known : (childCode base .closer).Valid := entry.textValid _ (child_code_listed base .closer)
  have align := child_aligned entry .closer
  have marker : (92, Callee.closer) ∈ calls := by decide +kernel
  refine ⟨?_, start ▸ align, start ▸ pcValue, ?_, ?_, ?_, back ▸ returnArg,
    left.symm ▸ leftFit, right.symm ▸ rightFit, third.symm ▸ targetFit, stack, back ▸ resume_halfword entry marker,
    ?_, ?_⟩
  · rw [start, left, right, third]
    have user : t.regs.get? .cur_privilege = some .User :=
      (frame.stable.1.registers _ rfl).trans entry.platform.user
    have stable (u : Machine) (same : Preserves t u) := (frame_closer frame same).stable
    have loaded : ImageMapped (view p t) calleeStart := by
      intro j fit
      have inRange : j < Discv5.Model.Closer.Image.riscv64Bytes.length := by
        simpa only [linkedBytes, List.length_map] using fit
      have h := child_loaded entry frame .closer j inRange
      simpa only [calleeStart, childImage, linkedBytes, List.getElem!_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem inRange, Option.map_some, Option.getD_some] using h
    refine ⟨⟨user, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, loaded, known, ?_⟩
    · intro u same
      have profile := entry.platform.profile u (stable u same).1
      exact ⟨profile.1, profile.2.1⟩
    · intro u same addr width sizes span
      have ordinary := entry.platform.fetchRam u (stable u same) addr width sizes
        ⟨childCode base .closer, child_code_listed base .closer, span⟩
      have equalMapping : view p u = view p t := by simp [view, same.memory]
      exact equalMapping ▸ ordinary.ordinary
    · intro u same addr within
      have ordinary := entry.platform.bytesRam u (stable u same) addr (loans addr within)
      have equalMapping : view p u = view p t := by simp [view, same.memory]
      exact equalMapping ▸ ordinary.ordinary
    · intro u same addr within
      exact entry.platform.addressUnmasked u (stable u same) addr (loans addr within)
    · obtain ⟨status, _, reg, mprv, _⟩ := entry.platform.dataProfile t frame.stable
      exact ⟨status, reg, mprv⟩
    · intro u same
      obtain ⟨_, mode, _, _, translate⟩ := entry.platform.dataProfile u (stable u same)
      exact ⟨mode, translate⟩
    · intro address within
      exact (entry.platform.execGrant address ⟨childCode base .closer, child_code_listed base .closer, within⟩).1
    · intro address within
      exact (entry.platform.readGrant address (loans address within)).1
    · change (childPC base .closer).toNat % 2 = 0
      omega
  · simpa [Discv5.Model.Closer.RISCV64.left, leftArg] using leftArg
  · simpa [Discv5.Model.Closer.RISCV64.right, rightArg] using rightArg
  · simpa [Discv5.Model.Closer.RISCV64.target, targetArg] using targetArg
  · rw [back]
    exact (entry.platform.execGrant _ ⟨code base, code_listed base, resume_inside entry marker⟩).1
  · intro site listed eq
    rw [back, start] at eq
    have bounds := (Discv5.Model.Closer.RISCV64.site_bounds listed).1
    change site.offset + 4 ≤ 60 at bounds
    have inside : (childCode base .closer).Contains (calleeStart + BitVec.ofNat 64 site.offset) :=
      offset_in_region known (by change site.offset < 60; omega)
    exact resume_outside_child entry marker (eq.symm ▸ inside)

end Discv5.CandidateInsert.RISCV64
