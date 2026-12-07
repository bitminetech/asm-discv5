import Proofs.Discv5ENREndpointARM64Memory
import Requirements.Discv5ENREndpointARM64

namespace Discv5.ENREndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (Within allPerm_split)
open Discv5.Copy.ARM64 (canRead_split)

set_option linter.unusedSimpArgs false

theorem region_offset (r : Region) (valid : r.Valid) (i : Nat) (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at valid
  have bound : i < 2^64 := by omega
  have total : r.base.toNat + i < 2^64 := by omega
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt total]
  omega

theorem within_region (r : Region) (valid : r.Valid) {a : Addr} (whereAt : Within r.base r.size a) :
    r.Contains a := by
  obtain ⟨i, inside, rfl⟩ := whereAt
  exact region_offset r valid i inside

theorem input_valid {s : State} (entry : Entry s) : (input s).Valid := by
  have fits : (source s).toNat + 128 ≤ 2^64 := entry.inputValid
  change (source s + 80#64).toNat + 48 ≤ 2^64
  rw [BitVec.toNat_add]
  change ((source s).toNat + 80) % 2^64 + 48 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem permission_slice (m : Memory) (a : Addr) (off width extent : Nat)
    (fit : off + width ≤ extent)
    (all : m.canWrite a extent = true) :
    m.canWrite (a + BitVec.ofNat 64 off) width = true := by
  unfold Memory.canWrite at all ⊢
  rw [show extent = off + (width + (extent - (off + width))) by omega, allPerm_split,
    allPerm_split] at all
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).2).1

theorem canRead_slice (m : Memory) (a : Addr) (off width extent : Nat)
    (fit : off + width ≤ extent)
    (all : m.canRead a extent = true) :
    m.canRead (a + BitVec.ofNat 64 off) width = true := by
  rw [show extent = off + (width + (extent - (off + width))) by omega, canRead_split,
    canRead_split] at all
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).2).1

theorem inputSlice {s t : State} (entry : Entry s) (frame : Frame (destination s) s.mem t.mem)
    (off width : Nat) (low : 80 ≤ off) (fit : off + width ≤ 128) :
    t.mem.canRead (source s + BitVec.ofNat 64 off) width = true ∧
      (∀ i < width, t.mem.cells (source s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
        s.mem.cells (source s + BitVec.ofNat 64 off + BitVec.ofNat 64 i)) := by
  have tracked (i : Nat) : source s + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
      (input s).base + BitVec.ofNat 64 (off - 80 + i) := by
    change source s + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
      source s + 80#64 + BitVec.ofNat 64 (off - 80 + i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
      show 80#64 = BitVec.ofNat 64 80 from rfl, ← BitVec.ofNat_add]
    rw [show off + i = 80 + (off - 80 + i) by omega]
  have cells (i : Nat) (size : i < width) :
      t.mem.cells (source s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
        s.mem.cells (source s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
    apply frame.1
    intro writeSpan
    have readSpan : (input s).Contains (source s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
      rw [tracked]
      exact region_offset (input s) (input_valid entry) _ (by change off - 80 + i < 48; omega)
    exact entry.separateInput _ readSpan (within_region (output s) entry.outputValid writeSpan)
  refine ⟨?_, cells⟩
  rw [canRead_same _ _ cells]
  have initial : source s + BitVec.ofNat 64 off = (input s).base + BitVec.ofNat 64 (off - 80) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] using tracked 0
  rw [initial]
  exact canRead_slice _ _ _ _ 48 (by omega) entry.readable

theorem outputSlice {s t : State} (entry : Entry s) (frame : Frame (destination s) s.mem t.mem)
    (off width : Nat) (fits : off + width ≤ 32) :
    t.mem.canWrite (destination s + BitVec.ofNat 64 off) width = true := by
  rw [canWrite_frame frame]
  exact permission_slice _ _ _ _ _ fits entry.writable

private theorem kept_write (s : State) (i : BitVec 5) (v : Addr) (scratch : Volatile i) :
    kept (s.writeReg64 (.gpr i) v) = kept s := by
  have genuine : (i == 31#5) = false := by
    by_cases equal : i = 31#5
    · subst i
      simp [Volatile] at scratch
    · simpa using equal
  simp only [kept, State.writeReg64, genuine, Bool.false_eq_true, if_false]
  congr
  funext r
  by_cases ignore : r = 0#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5
  · simp [ignore]
  · have distinct : r ≠ i := fun eq => ignore (eq.symm ▸ scratch)
    simp [ignore, RegFile.read, RegFile.write, distinct]

theorem kept_writeReg (s : State) (r : BitVec 5) (v : Addr) (scratch : Volatile r) :
    kept (s.writeReg64 (.gpr r) v).advancePC = kept s :=
  kept_write s r v scratch

theorem kept_x0 (s : State) (v : Addr) : kept (s.writeReg64 .x0 v) = kept s :=
  kept_write s 0 v (by simp [Volatile])
theorem kept_x9 (s : State) (v : Addr) : kept (s.writeReg64 (.gpr 9) v) = kept s :=
  kept_write s 9 v (by simp [Volatile])
theorem kept_x10 (s : State) (v : Addr) : kept (s.writeReg64 (.gpr 10) v) = kept s :=
  kept_write s 10 v (by simp [Volatile])
theorem kept_x11 (s : State) (v : Addr) : kept (s.writeReg64 (.gpr 11) v) = kept s :=
  kept_write s 11 v (by simp [Volatile])

theorem kept_link {s t : State} (h : kept t = kept s) : link t = link s :=
  show link (kept t) = link (kept s) from congrArg link h

theorem kept_destination {s t : State} (h : kept t = kept s) : destination t = destination s :=
  show destination (kept t) = destination (kept s) from congrArg destination h

structure Active (initial current : State) : Prop where
  frame : Frame (destination initial) initial.mem current.mem
  keep : kept current = kept initial

theorem Active.refl (s : State) : Active s s := ⟨Frame.refl _ _, rfl⟩

structure Segment (initial s t : State) (sites : List Site) : Prop where
  replay : Replay initial.pc (link initial) s (sites.map (observationAt initial)) t
  frame : Frame (destination initial) s.mem t.mem
  keep : kept t = kept s

theorem Active.advance {initial s t : State} {slots : List Site}
    (current : Active initial s) (steps : Segment initial s t slots) : Active initial t :=
  ⟨current.frame.trans steps.frame, steps.keep.trans current.keep⟩

theorem Segment.trans {initial s t u : State} {head tail : List Site}
    (a : Segment initial s t head) (b : Segment initial t u tail) :
    Segment initial s u (head ++ tail) :=
  ⟨by rw [List.map_append]; exact a.replay.append b.replay, a.frame.trans b.frame, b.keep.trans a.keep⟩

theorem onSite {initial s t : State} (entry : Entry initial) (active : Active initial s)
    (i : Site) (atPC : s.pc = sitePC initial.pc i)
    (effect : (program initial.pc).evalInst (instructionAt i) s = t)
    (event : observe s (instructionAt i) = observationAt initial i)
    (frame : Frame (destination initial) s.mem t.mem) (keep : kept t = kept s) :
    Segment initial s t [i] := by
  have resident : ImageLoaded initial.pc s.mem := active.frame.image
    (fun a inside => entry.separateCode a (within_region (code initial) entry.codeValid inside) ∘
      within_region (output initial) entry.outputValid) entry.loaded
  have live : s.status = .Running := (congrArg State.status active.keep).trans entry.status
  have noReturn (same : s.pc = link initial) : False := by
    apply entry.returnOutside
    rw [← same, atPC]
    exact region_offset (code initial) entry.codeValid _ (by change 4 * i.val < 116; have bound := i.isLt; omega)
  have fetched := fetch_image resident i
  rw [← atPC] at fetched
  refine ⟨?_, frame, keep⟩
  change Replay initial.pc (link initial) s [observationAt initial i] t
  rw [← event, ← effect]
  exact .next live noReturn fetched (.done _)

theorem nextPC {base : Addr} {s : State} (i j : Site) (pc : s.pc = sitePC base i)
    (next : i.val + 1 = j.val) :
    s.pc + 4#64 = sitePC base j := by
  rw [pc]
  unfold sitePC
  have offset : 4 * i.val + 4 = 4 * j.val := by omega
  rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, offset]

end Discv5.ENREndpoint.ARM64
