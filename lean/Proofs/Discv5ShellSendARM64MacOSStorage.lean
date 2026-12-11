import Proofs.Discv5ShellSendARM64MacOSEpilogue

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (slot saveOrder savedBytes saved_pair read64_write64
  write64_outside read64_write64_disjoint)

set_option maxRecDepth 5500
set_option maxHeartbeats 900000

theorem eventAwayFromFrame {loader table socket act s} (entry : Entry loader table socket act s) :
    (frame s).Disjoint (eventStorage s) := by
  have apart := entry.separateWritable
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at apart
  exact apart.1 _ (.inr (.inl rfl))

def savedFrame (s : State) : Region := ⟨(frame s).base, 64⟩

def Saved (s t : State) : Prop :=
  ∀ a, (savedFrame s).Contains a → t.mem.cells a = (p5 s).mem.cells a

theorem savedInside (s : State) (a : Address) (saved : (savedFrame s).Contains a) :
    (frame s).Contains a := by
  obtain ⟨lo, hi⟩ := saved
  exact ⟨lo, by change a.toNat < (frame s).base.toNat + 192; change a.toNat < (frame s).base.toNat + 64 at hi; omega⟩

theorem eventSaved {loader table socket act s t} (entry : Entry loader table socket act s)
    (saved : Saved s t) (site off : Nat) (value : Address) (fit : off + 8 ≤ 24) :
    Saved s (eventAt s site off value t) := by
  intro a inStack
  refine (write64_outside _ _ _ _ ?_).trans (saved a inStack)
  rintro ⟨i, inside, h⟩
  have inEvent := offset_span (entry.validData (eventStorage s) (by simp)) fit i inside
  exact eventAwayFromFrame entry a (savedInside s a inStack) (h ▸ inEvent)

theorem preambleSaved {loader table socket act s} (entry : Entry loader table socket act s) :
    Saved s (pBranch s) := by
  have part : Saved s (p10 s) := eventSaved entry (t := p9 s) (fun _ _ => rfl) 10 0 24 (by decide)
  have next : Saved s (p12 s) := eventSaved entry (t := p11 s) part 12 8 7 (by decide)
  exact eventSaved entry next 13 16 0 (by decide)

private theorem offsetNat {r : Region} (valid : r.Valid) {i : Nat} (fit : i < r.size) :
    (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + i < 2 ^ 64)]

theorem afterChildSaved {loader table socket dest payload s t trace}
    (entry : Entry loader table socket (.send dest payload) s)
    (done : Discv5.ShellSockaddr.ARM64.Completed .macos (childBase s.pc) (childReturn s.pc) (atChild s) trace t) :
    Saved s t := by
  have stack := entry.validData (frame s) (by simp)
  have before : Saved s (atChild s) := preambleSaved entry
  have childMemory := (ARM64.MacOS.discv5_shell_sockaddr.equal.memorySafety _ _ _ (childEntry entry) done).2.1
  intro a inStack
  refine (childMemory a ?_).trans (before a inStack)
  rintro ⟨i, inside, h⟩
  change a = (frame s).base + 64#64 + BitVec.ofNat 64 i at h
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add] at h
  have low := offsetNat stack (i := 64 + i) (by change 64 + i < 192; omega)
  have high := inStack.2
  change a.toNat < (frame s).base.toNat + 64 at high
  rw [h, low] at high
  omega

private def shifted (s : State) : State := s.writeReg64 .sp ((frame s).base + 96#64)

private theorem shifted_frame (s : State) : (Discv5.Bucket.ARM64.stack (shifted s)).base = (frame s).base := by
  change (frame s).base + 96#64 - 96#64 = (frame s).base
  exact BitVec.add_sub_cancel _ _

private theorem shifted_saved (s : State) (n : Nat) : savedBytes (shifted s) n = savedBytes s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [savedBytes, ih]
    congr 2 <;> first
      | rfl
      | (cases n with
        | zero => rfl
        | succ n => cases n with
          | zero => rfl
          | succ n => cases n with
            | zero => rfl
            | succ n => cases n with
              | zero => rfl
              | succ n => cases n <;> rfl)

private theorem saveRegUnchanged (s : State) (r : Reg) (reg : r ≠ .sp) :
    (shifted s).readReg64 r = s.readReg64 r := by
  cases r with
  | sp => contradiction
  | gpr i => rfl
  | xzr => rfl

private theorem saveOrderNoSP (k : Nat) (inside : k < 4) :
    (saveOrder k).1 ≠ .sp ∧ (saveOrder k).2 ≠ .sp := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> decide

private theorem pushedWords (s : State) (k : Nat) (inside : k < 4) :
    let m := s.mem.writeBytes (frame s).base (savedBytes s 4)
    m.read64 (slot (frame s).base (2 * k)) = s.readReg64 (saveOrder k).1 ∧
    m.read64 (slot (frame s).base (2 * k + 1)) = s.readReg64 (saveOrder k).2 := by
  have native := saved_pair (shifted s) 4 (by decide) (k := k) inside
  have validRegs := saveOrderNoSP k inside
  simpa only [shifted_frame, shifted_saved, saveRegUnchanged s _ validRegs.1,
    saveRegUnchanged s _ validRegs.2] using native

theorem stackSavedPair {loader table socket act s t} (entry : Entry loader table socket act s)
    (saved : Saved s t) (k : Nat) (inside : k < 4) :
    t.mem.read64 (slot (frame s).base (2 * k)) = s.readReg64 (saveOrder k).1 ∧
    t.mem.read64 (slot (frame s).base (2 * k + 1)) = s.readReg64 (saveOrder k).2 := by
  have pairs := pushedWords s k inside
  have stack := entry.validData (frame s) (by simp)
  have same (j : Nat) (fit : j < 8) :
      t.mem.read64 (slot (frame s).base j) =
        (s.mem.writeBytes (frame s).base (savedBytes s 4)).read64 (slot (frame s).base j) := by
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro i hi
    change t.mem.cells _ = (p5 s).mem.cells _
    apply saved
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have p := offsetNat stack (i := 8 * j + i) (by change 8 * j + i < 192; omega)
    change (frame s).base.toNat ≤ _ ∧ _ < (frame s).base.toNat + 64
    rw [p]
    omega
  exact ⟨(same (2 * k) (by omega)).trans pairs.1, (same (2 * k + 1) (by omega)).trans pairs.2⟩

theorem writeEventOther {loader table socket act s t} (entry : Entry loader table socket act s)
    (site off other : Nat) (value : Address) (fit : off + 8 ≤ 24) (otherFits : other + 8 ≤ 24)
    (apart : off + 8 ≤ other ∨ other + 8 ≤ off) :
    (eventAt s site off value t).mem.read64 ((eventStorage s).base + BitVec.ofNat 64 other) =
      t.mem.read64 ((eventStorage s).base + BitVec.ofNat 64 other) := by
  apply read64_write64_disjoint
  intro i hi
  rintro ⟨j, hj, h⟩
  have valid := entry.validData (eventStorage s) (by simp)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  have pi := offsetNat valid (i := other + i) (by change other + i < 24; omega)
  have pj := offsetNat valid (i := off + j) (by change off + j < 24; omega)
  have eq := congrArg BitVec.toNat h
  rw [pi, pj] at eq
  omega

theorem preambleEvent {loader table socket act s} (entry : Entry loader table socket act s) :
    encodeEvent s (pBranch s) {} := by
  have e0 : (p10 s).mem.read64 ((eventStorage s).base + BitVec.ofNat 64 0) = 24 :=
    read64_write64 _ _ _
  have e1 : (p12 s).mem.read64 ((eventStorage s).base + BitVec.ofNat 64 8) = 7 :=
    read64_write64 _ _ _
  have e2 : (p13 s).mem.read64 ((eventStorage s).base + BitVec.ofNat 64 16) = 0 :=
    read64_write64 _ _ _
  have first := (writeEventOther entry (t := p12 s) 13 16 0 0 (by decide) (by decide) (.inr (by decide))).trans
    ((writeEventOther entry (t := p11 s) 12 8 0 7 (by decide) (by decide) (.inr (by decide))).trans e0)
  have second := (writeEventOther entry (t := p12 s) 13 16 8 0 (by decide) (by decide) (.inr (by decide))).trans e1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  exact ⟨first, second, e2⟩

theorem childEvent {loader table socket dest payload s t trace}
    (entry : Entry loader table socket (.send dest payload) s)
    (done : Discv5.ShellSockaddr.ARM64.Completed .macos (childBase s.pc) (childReturn s.pc) (atChild s) trace t) :
    encodeEvent s t {} := by
  have childMemory := (ARM64.MacOS.discv5_shell_sockaddr.equal.memorySafety _ _ _ (childEntry entry) done).2.1
  have unchanged (off : Nat) (fits : off + 8 ≤ 24) :
      t.mem.read64 ((eventStorage s).base + BitVec.ofNat 64 off) =
        (pBranch s).mem.read64 ((eventStorage s).base + BitVec.ofNat 64 off) := by
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro i hi
    apply childMemory
    rintro ⟨j, hj, h⟩
    have inOutput := offset_span (entry.validData (frame s) (by simp)) (off := 64) (width := 32)
      (by change 96 ≤ 192; decide) j hj
    have inEvent := offset_span (entry.validData (eventStorage s) (by simp)) fits i hi
    exact eventAwayFromFrame entry _ inOutput (h ▸ inEvent)
  have base := preambleEvent entry
  have first := unchanged 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  exact ⟨first.trans base.1, (unchanged 8 (by decide)).trans base.2.1, (unchanged 16 (by decide)).trans base.2.2⟩

theorem writtenEvent {loader table socket act s t} (entry : Entry loader table socket act s)
    (prepared : encodeEvent s t {}) (errno : UInt64) :
    encodeEvent s (eventAt s 35 16 errno.toBitVec t) {error := errno} := by
  have sz := writeEventOther entry (t := t) 35 16 0 errno.toBitVec (by decide) (by decide) (.inr (by decide))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at sz
  have kind := writeEventOther entry (t := t) 35 16 8 errno.toBitVec (by decide) (by decide) (.inr (by decide))
  exact ⟨sz.trans prepared.1, kind.trans prepared.2.1, read64_write64 _ _ _⟩

theorem importDataOutside {loader table socket act s u}
    (entry : Entry loader table socket act s) (env : Environment) (name : Import)
    {p : Address} (awayHelper : ¬(helperStack s).Contains p)
    (awaySlot : ¬(Region.mk (lazySlot s.pc name) 8).Contains p) :
    (importState loader env s name u).mem.cells p = u.mem.cells p := by
  unfold importState
  cases loader.binding name
  · let stub := afterStub s.pc name (importTarget loader s.pc name) u
    change ((atBinder loader s (sharedHelper s.pc name stub)).mem.write64
      (lazySlot s.pc name) (loader.api name)).cells p = _
    rw [binderMemory]
    have stackValid := entry.valid (helperStack s) (by simp)
    have slotValid := entry.valid (Region.mk (lazySlot s.pc name) 8)
      (List.mem_append_left _ (List.mem_append_right _ (slotMember s name)))
    have low : ¬Discv5.Zero.ARM64.Within (helperStack s).base 8 p := by
      rintro ⟨i, fit, rfl⟩
      apply awayHelper
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        offset_span stackValid (off := 0) (width := 8) (by change 8 ≤ 16; decide) i fit
    have high : ¬Discv5.Zero.ARM64.Within ((helperStack s).base + 8#64) 8 p := by
      rintro ⟨i, fit, rfl⟩
      exact awayHelper (offset_span stackValid (off := 8) (width := 8) (by change 16 ≤ 16; decide) i fit)
    have slot : ¬Discv5.Zero.ARM64.Within (lazySlot s.pc name) 8 p := by
      rintro ⟨i, fit, rfl⟩
      exact awaySlot (Discv5.Bucket.ARM64.offset_in slotValid fit)
    rw [write64_outside _ _ _ _ slot, write64_outside _ _ _ _ high, write64_outside _ _ _ _ low]
    rfl
  · rfl

theorem writableDuringImport {loader table socket act s u}
    (entry : Entry loader table socket act s) (env : Environment) (name : Import)
    {p : Address} (inside : writable s p) :
    (importState loader env s name u).mem.cells p = u.mem.cells p := by
  have sep := entry.separateWritable
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at sep
  have slot := slotMember s name
  have member : Region.mk (lazySlot s.pc name) 8 ∈
      executableRegions s ++ loaderData s.pc ++ [context s, actionStorage s act] :=
    List.mem_append_left _ (List.mem_append_right _ slot)
  apply importDataOutside entry env name
  · intro helper
    rcases inside with frameHit | eventHit
    · exact (sep.1 _ (.inl rfl)) _ frameHit helper
    · exact (sep.2.1 _ (.inl rfl)) _ helper eventHit
  · intro slotHit
    rcases inside with frameHit | eventHit
    · exact entry.disjointWrites _ (by simp) _ member _ slotHit frameHit
    · exact entry.disjointWrites _ (by simp) _ member _ slotHit eventHit

theorem importSaved {loader table socket act s u}
    (entry : Entry loader table socket act s) (env : Environment) (name : Import) (saved : Saved s u) :
    Saved s (importState loader env s name u) := by
  intro p fixed
  exact (writableDuringImport entry env name (.inl (savedInside s p fixed))).trans (saved p fixed)

theorem importEvent {loader table socket act s u}
    (entry : Entry loader table socket act s) (env : Environment) (name : Import) {event : SentEvent}
    (prepared : encodeEvent s u event) :
    encodeEvent s (importState loader env s name u) event := by
  have stable (off : Nat) (fit : off + 8 ≤ 24) :
      (importState loader env s name u).mem.read64 ((eventStorage s).base + BitVec.ofNat 64 off) =
        u.mem.read64 ((eventStorage s).base + BitVec.ofNat 64 off) := by
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro i hi
    exact writableDuringImport entry env name
      (.inr (offset_span (entry.validData (eventStorage s) (by simp)) fit i hi))
  have size := stable 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at size
  exact ⟨size.trans prepared.1, (stable 8 (by decide)).trans prepared.2.1,
    (stable 16 (by decide)).trans prepared.2.2⟩

end Discv5.ShellSend.ARM64.MacOS
