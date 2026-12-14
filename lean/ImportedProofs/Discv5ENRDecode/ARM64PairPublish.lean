import ImportedProofs.Discv5ENRDecode.ARM64PairWrite
import ImportedProofs.Discv5ENRDecode.ARM64PairHeader

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.Zero.ARM64 (Within)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

structure PairSlotAccess (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : Prop where
  codeApart : ∀ i < (program base target).code.length,
    ¬ Within (s.readReg64 .x17) 24 ((program base target).base + BitVec.ofNat 64 i)
  rowApart : ∀ i < 24,
    ¬ Within (s.readReg64 .x17) 24 (s.readReg64 .x12 + BitVec.ofNat 64 i)
  kindRead : s.mem.canRead (s.readReg64 .x12) 8 = true
  offsetRead : s.mem.canRead (s.readReg64 .x12 + 8#64) 8 = true
  widthRead : s.mem.canRead (s.readReg64 .x12 + 16#64) 8 = true
  writeKey : s.mem.canWrite (s.readReg64 .x17) 4 = true
  writeKeyLength : s.mem.canWrite (s.readReg64 .x17 + 4#64) 4 = true
  writeValue : s.mem.canWrite (s.readReg64 .x17 + 8#64) 4 = true
  writeValueLength : s.mem.canWrite (s.readReg64 .x17 + 12#64) 4 = true
  writeKind : s.mem.canWrite (s.readReg64 .x17 + 16#64) 4 = true

private theorem pairRowRead {initial final : Memory} {slot row : BitVec 64}
    (frame : PairFrame slot initial final) (apart : ∀ i < 24, ¬ Within slot 24 (row + BitVec.ofNat 64 i))
    (off : Nat) (fit : off + 8 ≤ 24) :
    let a := row + BitVec.ofNat 64 off
    final.canRead a 8 = initial.canRead a 8 ∧ final.read64 a = initial.read64 a := by
  let a := row + BitVec.ofNat 64 off
  have cells : ∀ i < 8, final.cells (a + BitVec.ofNat 64 i) = initial.cells (a + BitVec.ofNat 64 i) := by
    intro i bound
    apply frame.1
    rw [show a = row + BitVec.ofNat 64 off from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact apart _ (by omega)
  exact ⟨Discv5.ENREndpoint.ARM64.canRead_same a 8 cells, Discv5.ENREndpoint.ARM64.read64_same a cells⟩

def pairSpanOffset (s : State) : BitVec 64 :=
  let row := s.readReg64 .x12
  let off := s.mem.read64 (row + 8)
  if s.mem.read64 row = 1#64 then off else off - BitVec.ofNat 64 (listHeaderSize (s.mem.read64 (row + 16)))

def pairSpanWidth (s : State) : BitVec 64 :=
  let row := s.readReg64 .x12
  let n := s.mem.read64 (row + 16)
  if s.mem.read64 row = 1#64 then n else n + BitVec.ofNat 64 (listHeaderSize n)

def pairSlotMemory (base : BitVec 64) (s : State) : Memory :=
  let out := s.readReg64 .x17
  (((pairWritePrefix base s).mem).write32 (out + 8) ((pairSpanOffset s).truncate 32)).write32
    (out + 12) ((pairSpanWidth s).truncate 32)

theorem publishPairSpan {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x1c8) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (access : PairSlotAccess base target s) :
    ∃ out, Steps (program base target) s out ∧
      out.pc = (base + if s.mem.read64 (s.readReg64 .x12) = 1#64 then 0x228 else 0x3b0) ∧
      out.mem = pairSlotMemory base s ∧ PairFrame (s.readReg64 .x17) s.mem out.mem ∧
      out.status = .Running ∧ out.sp = s.sp ∧
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 16#5 →
        out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      out.readReg64 .x10 = pairSpanOffset s ∧ out.readReg64 .x11 = pairSpanWidth s := by
  let a := pairWritePrefix base s
  let b := pairValueFields base a
  let row := s.readReg64 .x12
  let width := s.mem.read64 (row + 16)
  let offset := s.mem.read64 (row + 8)
  let slot := s.readReg64 .x17
  have first : Steps (program base target) s a :=
    pairWritePrefix_steps pc live loaded access.codeApart (fun i hi => access.rowApart i (by omega))
      access.kindRead access.writeKey access.writeKeyLength access.writeKind
  have frame : PairFrame slot s.mem a.mem := pairWritePrefix_frame base s
  have image : (program base target).CodeLoaded a.mem := loadedAfterPairFrame loaded frame access.codeApart
  have aRow : a.readReg64 .x12 = row := by simp [a, pairWritePrefix, row, Reg.x9, Reg.x12]
  have aKind : a.readReg64 .x9 = s.mem.read64 row := by simp [a, pairWritePrefix, row, Reg.x9]
  have readOffset := pairRowRead frame access.rowApart 8 (by decide)
  have readWidth := pairRowRead frame access.rowApart 16 (by decide)
  have second : Steps (program base target) a b := by
    apply pairValueFields_steps (base := base) (target := target) (s := a) rfl live image
    · rw [aRow]; exact readOffset.1.trans access.offsetRead
    · rw [aRow]; exact readWidth.1.trans access.widthRead
  have bImage : (program base target).CodeLoaded b.mem := image
  have bX10 : b.readReg64 .x10 = offset := by
    simp [b, pairValueFields, Reg.x10, Reg.x11, aRow, offset]
    exact readOffset.2
  have bX11 : b.readReg64 .x11 = width := by
    simp [b, pairValueFields, Reg.x11, aRow, width]
    exact readWidth.2
  have kept (r : BitVec 5) (n9 : r ≠ 9#5) (n10 : r ≠ 10#5) (n11 : r ≠ 11#5) :
      b.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    simp [b, a, pairValueFields, pairWritePrefix, State.setMem, State.setPC, State.setPState,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, n9, n10, n11]
  have bSlot : b.readReg64 .x17 = slot := kept 17#5 (by decide) (by decide) (by decide)
  have preserve (t : State) (mem : t.mem = b.mem) (out : t.readReg64 .x17 = slot) :
      PairFrame slot s.mem (pairSpanMemory t) := by
    have xy : PairFrame slot b.mem (pairSpanMemory t) := by
      simpa only [mem, out] using pairSpanMemory_frame t
    exact frame.trans xy
  have bw8 : b.mem.canWrite (slot + 8#64) 4 = true :=
    (frame.canWrite 4).trans access.writeValue
  have bw12 : b.mem.canWrite (slot + 12#64) 4 = true :=
    (frame.canWrite 4).trans access.writeValueLength
  by_cases string : s.mem.read64 row = 1#64
  · let out := (b.setMem (pairSpanMemory b)).setPC (base + 0x228)
    have bPC : b.pc = base + 0x220 := by simp [b, pairValueFields, aKind, string]
    have step : Steps (program base target) b out :=
      pairStringSpan_steps (base := base) (target := target) (s := b) bPC live bImage (bSlot.symm ▸ access.codeApart)
        (bSlot.symm ▸ bw8) (bSlot.symm ▸ bw12)
    have f : PairFrame slot s.mem out.mem := preserve b rfl bSlot
    have off : pairSpanOffset s = offset := by simp [pairSpanOffset, row, offset, string]
    have n : pairSpanWidth s = width := by simp [pairSpanWidth, row, width, string]
    refine ⟨out, appendSteps (appendSteps first second) step, by simp [out, row, string], ?_, f,
      live, rfl, fun r n9 n10 n11 _ => kept r n9 n10 n11, bX10.trans off.symm, bX11.trans n.symm⟩
    change pairSpanMemory b = _
    simp only [pairSpanMemory, bSlot, bX10, bX11, pairSlotMemory, off, n]
    rfl
  · let c := listHeaderGate base b
    let d := if width.toNat ≤ 55 then c else longListHeader base c
    have bPC : b.pc = base + 0x1ec := by simp [b, pairValueFields, aKind, string]
    have third : Steps (program base target) b c := listHeaderGate_steps (base := base) (target := target) (s := b) bPC live bImage
    have shortPC : c.pc = (base + if width.toNat ≤ 55 then 0x20c else 0x1f8) := by
      simp only [c, listHeaderGate, bX11, State.setPC]
    have fourth : Steps (program base target) c d := by
      by_cases short : width.toNat ≤ 55
      · simpa only [d, if_pos short] using (Steps.refl c : Steps (program base target) c c)
      · simpa only [d, if_neg short] using
          longListHeader_steps (base := base) (target := target) (s := c) (by simpa only [if_neg short] using shortPC) live bImage
    have dPC : d.pc = base + 0x20c := by
      by_cases short : width.toNat ≤ 55
      · simp only [d, shortPC, if_pos short]
      · simp [d, longListHeader, short]
    have dX10 : d.readReg64 .x10 = offset := by
      by_cases short : width.toNat ≤ 55 <;>
        simp [d, c, listHeaderGate, longListHeader, short, Reg.x9, Reg.x10, Reg.x16, bX10]
    have dX11 : d.readReg64 .x11 = width := by
      by_cases short : width.toNat ≤ 55 <;>
        simp [d, c, listHeaderGate, longListHeader, short, Reg.x9, Reg.x11, Reg.x16, bX11]
    have dHeader : d.readReg64 .x9 = BitVec.ofNat 64 (listHeaderSize width) := by
      by_cases short : width.toNat ≤ 55 <;>
        simp [d, c, listHeaderGate, longListHeader, listHeaderSize, short, Reg.x9, Reg.x11, bX11]
    have dSlot : d.readReg64 .x17 = slot := by
      by_cases short : width.toNat ≤ 55 <;>
        simp [d, c, listHeaderGate, longListHeader, short, Reg.x9, Reg.x16, Reg.x17, bSlot]
    have dMem : d.mem = b.mem := by
      by_cases short : width.toNat ≤ 55 <;> simp only [d, if_pos, short] <;> rfl
    have dLive : d.status = .Running := by
      by_cases short : width.toNat ≤ 55 <;> simpa [d, c, listHeaderGate, longListHeader, short] using live
    have dSP : d.sp = s.sp := by
      by_cases short : width.toNat ≤ 55 <;> simp only [d, if_pos, short] <;> rfl
    let out := pairListSpan base d
    let t := (d.writeReg64 .x10 (d.readReg64 .x10 - d.readReg64 .x9)).writeReg64 .x11
      (d.readReg64 .x11 + d.readReg64 .x9)
    have last : Steps (program base target) d out :=
      pairListSpan_steps (base := base) (target := target) (s := d) dPC dLive (dMem.symm ▸ bImage) (dSlot.symm ▸ access.codeApart)
        (dSlot.symm ▸ dMem.symm ▸ bw8) (dSlot.symm ▸ dMem.symm ▸ bw12)
    have tSlot : t.readReg64 .x17 = slot := by simp [t, Reg.x10, Reg.x11, Reg.x17, dSlot]
    have f : PairFrame slot s.mem out.mem := preserve t dMem tSlot
    have off : t.readReg64 .x10 = pairSpanOffset s := by
      simp [t, Reg.x10, Reg.x11, dX10, dHeader, pairSpanOffset, string, row, offset, width]
    have n : t.readReg64 .x11 = pairSpanWidth s := by
      simp [t, Reg.x11, dX11, dHeader, pairSpanWidth, string, row, width]
    refine ⟨out, appendSteps (appendSteps (appendSteps (appendSteps first second) third) fourth) last,
      by simp [out, pairListSpan, row, string], ?_, f, dLive, dSP, ?_, off, n⟩
    · change pairSpanMemory t = _
      simp only [pairSpanMemory, tSlot, off, n, pairSlotMemory]
      change (d.mem.write32 _ _).write32 _ _ = _
      rw [dMem]
      rfl
    · intro r n9 n10 n11 n16
      have td : out.readReg64 (.gpr r) = d.readReg64 (.gpr r) := by
        simp [out, pairListSpan, State.setPC, State.setMem, State.readReg64, State.writeReg64,
          RegFile.read, RegFile.write, n10, n11]
      have db : d.readReg64 (.gpr r) = b.readReg64 (.gpr r) := by
        by_cases short : width.toNat ≤ 55 <;>
          simp [d, c, listHeaderGate, longListHeader, short, State.setPC, State.setPState,
            State.readReg64, State.writeReg64, RegFile.read, RegFile.write, n9, n16]
      exact td.trans (db.trans (kept r n9 n10 n11))

end Discv5.ENRDecode.ARM64
