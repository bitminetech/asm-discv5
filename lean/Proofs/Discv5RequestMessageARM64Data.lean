import Proofs.Discv5RequestMessageARM64Step

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt eval_load8 eval_load64)
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length)
open Discv5.Copy.ARM64 (canRead_split)

set_option maxRecDepth 7000

def plain (base : Address) (i : Site) : Access := ⟨sitePC base i, none, none⟩
def readEvent (base : Address) (i : Site) (a : Address) (n : Nat) : Access := ⟨sitePC base i, some (a, n), none⟩
def writeEvent (base : Address) (i : Site) (a : Address) (n : Nat) : Access := ⟨sitePC base i, none, some (a, n)⟩

theorem read_subrange (m : Memory) (base : Address) (extent off width : Nat)
    (readable : m.canRead base extent = true) (fits : off + width ≤ extent) :
    m.canRead (base + BitVec.ofNat 64 off) width = true := by
  have split : extent = off + (width + (extent - off - width)) := by omega
  rw [split, canRead_split] at readable
  have tail := (Bool.and_eq_true_iff.mp readable).2
  rw [canRead_split] at tail
  exact (Bool.and_eq_true_iff.mp tail).1

theorem loan_read {s : State} (entry : Entry s) {r : Region} (listed : r ∈ readRegions s) :
    r.Valid ∧ s.mem.canRead r.base r.size = true := by
  simp only [readRegions, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact ⟨entry.requestValid, entry.requestRead⟩
  · exact ⟨entry.stateValid, entry.stateRead⟩
  · exact ⟨entry.sequenceValid, entry.sequenceRead⟩

theorem loan_byte {s : State} {m : Memory} (entry : Entry s) (frame : MemFrame s m)
    (r : Region) (loan : r ∈ readRegions s) (off width : Nat) (fit : off + width ≤ r.size) :
    ∀ j < width, m.read8 (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
      s.mem.read8 (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  intro j hj
  have point : r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (loan_read entry loan).1 (by omega)
  unfold Memory.read8
  rw [frame.outside _ (input_outside entry loan point)]

theorem word_agrees {m n : Memory} {addr : Address}
    (same : ∀ i < 8, m.read8 (addr + BitVec.ofNat 64 i) = n.read8 (addr + BitVec.ofNat 64 i)) :
    m.read64 addr = n.read64 addr := by
  unfold Memory.read64
  rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
    same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

theorem half_agrees {m n : Memory} {addr : Address}
    (same : ∀ i < 2, m.read8 (addr + BitVec.ofNat 64 i) = n.read8 (addr + BitVec.ofNat 64 i)) :
    m.read16 addr = n.read16 addr := by
  unfold Memory.read16
  rw [same 0 (by decide), same 1 (by decide)]

theorem Cursor.loadWord {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (dst base : BitVec 5) (r : Region) (off : Nat)
    (loan : r ∈ readRegions initial) (fit : off + 8 ≤ r.size)
    (source : s.readReg64 (.gpr base) = r.base)
    (allow : clobbered dst = true) (register : dst ≠ 31#5)
    (opcode : instructions[i.val]! = .ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr base) (BitVec.ofNat 64 off)))
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let addr := r.base + BitVec.ofNat 64 off
    let t := writeAt s dst (initial.mem.read64 addr) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [readEvent initial.pc i addr 8] t ∧ Cursor initial j t := by
  have readable := cursor.mem.read _ _ (read_subrange initial.mem r.base r.size off 8 (loan_read entry loan).2 fit)
  have stable := word_agrees (loan_byte entry cursor.mem r loan off 8 fit)
  apply cursor.write entry dst _ allow
  · rw [opcode]
    change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr base) (BitVec.ofNat 64 off))) s = _
    rw [eval_load64 _ _ _ _ register (source.symm ▸ readable), source, stable, cursor.pc, site_add _ i j _ next]
  · rw [opcode]
    change (⟨s.pc, some (s.readReg64 (.gpr base) + BitVec.ofNat 64 off, 8), none⟩ : Access) = _
    rw [cursor.pc, source]

theorem Cursor.loadByte {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (dst base : BitVec 5) (r : Region) (off : Nat)
    (loan : r ∈ readRegions initial) (fit : off + 1 ≤ r.size)
    (source : s.readReg64 (.gpr base) = r.base)
    (allow : clobbered dst = true) (register : dst ≠ 31#5)
    (opcode : instructions[i.val]! = .ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr base) (BitVec.ofNat 64 off)))
    (next : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * j.val)) :
    let addr := r.base + BitVec.ofNat 64 off
    let t := writeAt s dst ((initial.mem.read8 addr).zeroExtend 64) (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [readEvent initial.pc i addr 1] t ∧ Cursor initial j t := by
  have readable := cursor.mem.read _ _ (read_subrange initial.mem r.base r.size off 1 (loan_read entry loan).2 fit)
  have stable := loan_byte entry cursor.mem r loan off 1 fit 0 (by decide)
  simp only [BitVec.add_zero] at stable
  apply cursor.write entry dst _ allow
  · rw [opcode]
    change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr base) (BitVec.ofNat 64 off))) s = _
    rw [eval_load8 _ _ _ _ register (source.symm ▸ readable), source, stable, cursor.pc, site_add _ i j _ next]
  · rw [opcode]
    change (⟨s.pc, some (s.readReg64 (.gpr base) + BitVec.ofNat 64 off, 1), none⟩ : Access) = _
    rw [cursor.pc, source]

def writePrefix (s : State) (p : Address) (byte : BitVec 8) (pc : Address) : State :=
  writeAt (s.setMem (s.mem.write8 p byte)) 20 (p + 1#64) pc

theorem Cursor.storePrefix {initial s : State} (entry : Entry initial) (cursor : Cursor initial 12 s)
    (dst : s.readReg64 (g 20) = source initial) (value : s.readReg64 (g 9) = 136#64) :
    let t := writePrefix s (source initial) 136 (sitePC initial.pc 13)
    Replay initial.pc (returnPC initial) s [writeEvent initial.pc 12 (source initial) 1] t ∧ Cursor initial 13 t := by
  have write : s.mem.canWrite (s.readReg64 (g 20)) 1 = true := by
    rw [dst]
    have grant := temp_grant entry cursor.mem 0 1 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using grant
  have effect : (program initial.pc).evalInst instructions[12]! s =
      writePrefix s (source initial) 136 (sitePC initial.pc 13) := by
    change (program initial.pc).evalInst (.str .B8 (g 9) (.PostIndex (g 20) 1)) s = _
    have exactStep : (program initial.pc).evalInst (.str .B8 (g 9) (.PostIndex (g 20) 1)) s =
        writePrefix s (s.readReg64 (g 20)) ((s.readReg64 (g 9)).truncate 8) (s.pc + 4#64) := by
      change (if !(s.mem.canWrite (s.readReg64 (g 20)) 1) then _ else _) = _
      rw [write]
      rfl
    rw [exactStep, dst, value, cursor.pc, site_add _ 12 13 _ rfl]
    rfl
  have trace : observe s instructions[12]! = writeEvent initial.pc 12 (source initial) 1 := by
    change (⟨s.pc, none, some (s.readReg64 (g 20), 1)⟩ : Access) = _
    rw [cursor.pc, dst]
    rfl
  refine ⟨cursor.instruction entry effect trace, rfl, cursor.live, ?_, cursor.sp, ?_⟩
  · change MemFrame initial (s.mem.writeBytes (source initial) [136])
    apply cursor.mem.writeBytes
    intro i hi
    exact .inr (.inr (.inl (offset_in (temporary_valid entry) (by change i < 37; simp at hi; omega))))
  · have memFrame : CoreFrame s (s.setMem (s.mem.write8 (source initial) 136)) :=
      ⟨rfl, fun _ _ => rfl⟩
    exact cursor.frame.trans (memFrame.trans (core_write _ 20 _ _ (by decide)))

end Discv5.RequestMessage.ARM64
