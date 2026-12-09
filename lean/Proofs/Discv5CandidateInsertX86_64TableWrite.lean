import Proofs.Discv5CandidateInsertX86_64PlaceCopy

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (writeN_outside offset_in)
set_option maxRecDepth 4096

def relative (r : GPR) (delta : Address) : Ea := {base := some r, disp := delta}

private theorem relative_addr (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).addr s pc = s.regs.get r + delta := by
  simp [Ea.addr, Ea.offset, relative]

def writeEvent (base : Address) (i : Site) (addr : Address) : Access :=
  ⟨sitePC base i, (instructionAt i).len, none, some (addr, 8)⟩

def writeWord (s : Cpu) (addr value pc : Address) : Cpu :=
  {s with mem := s.mem.writeSize .q addr value, rip := pc}

theorem MutableFrame.writeTable {a : Authority} {initial : Cpu} {memory : Mem}
    (entry : Entry a initial) (frame : MutableFrame initial memory) (addr value : Address)
    (inside : ∀ j < 8, (tableLoan initial).Contains (addr + BitVec.ofNat 64 j)) :
    MutableFrame initial (memory.writeSize .q addr value) := by
  apply frame.afterTable entry
  intro p outside
  unfold Mem.writeSize
  apply writeN_outside
  intro j hj eq
  exact outside (eq ▸ inside j hj)

theorem MutableCursor.clearAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : MutableCursor initial i s) (dst : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.mem (relative dst delta)) (.imm 0), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (inside : ∀ k < 8, (tableLoan initial).Contains (s.regs.get dst + delta + BitVec.ofNat 64 k)) :
    let t := writeWord s (s.regs.get dst + delta) 0 (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [writeEvent initial.rip i (s.regs.get dst + delta)] t ∧
      MutableCursor initial j t := by
  refine ⟨start.instruction entry ?_ ?_, rfl, start.live, start.frame.writeTable entry _ _ inside, start.stable⟩
  · rw [op]
    have lock : (Op.mov .q (.mem (relative dst delta)) (.imm 0)).lockIllegal = false := rfl
    simp only [step, Cpu.stopped, start.live, lock, Option.isSome_none, Bool.false_eq_true, if_false,
      Cpu.readOperand, Cpu.writeOperand, Value.trunc, Size.mask]
    rw [relative_addr, start.pc, site_add _ i j _ next]
    rfl
  · unfold writeEvent
    rw [op]
    simp only [observe, relative_addr, start.pc]


theorem MutableCursor.storeAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : MutableCursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.mem (relative dst delta)) (.reg src), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (inside : ∀ k < 8, (tableLoan initial).Contains (s.regs.get dst + delta + BitVec.ofNat 64 k)) :
    let t := writeWord s (s.regs.get dst + delta) (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [writeEvent initial.rip i (s.regs.get dst + delta)] t ∧
      MutableCursor initial j t := by
  refine ⟨start.instruction entry ?_ ?_, rfl, start.live, start.frame.writeTable entry _ _ inside, start.stable⟩
  · rw [op, step_mov_mem_reg .q _ src start.live rfl, relative_addr, start.pc, site_add _ i j _ next]
    simp [writeWord, Cpu.getReg, Value.trunc, Size.mask, show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
  · unfold writeEvent
    rw [op]
    simp only [observe, relative_addr, start.pc]

theorem count_word_table {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (j : Nat) (hj : j < 8) : (tableLoan initial).Contains (countAddress initial + BitVec.ofNat 64 j) := by
  have valid := entry.lookupValid
  change (lookup initial).toNat + Discv5.Reference.CandidateFind.lookupSize ≤ 2^64 at valid
  have low : (countAddress initial).toNat + 8 ≤ 2^64 := by
    rw [tableBaseNat entry]
    unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset
      Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize at valid
    omega
  have region : (⟨countAddress initial, 8⟩ : Region).Valid := low
  have point := offset_in region hj
  change (countAddress initial).toNat ≤ (countAddress initial + BitVec.ofNat 64 j).toNat ∧
    (countAddress initial + BitVec.ofNat 64 j).toNat < (countAddress initial).toNat + 8 at point
  change (countAddress initial).toNat ≤ (countAddress initial + BitVec.ofNat 64 j).toNat ∧
    (countAddress initial + BitVec.ofNat 64 j).toNat < (countAddress initial).toNat + (Discv5.Reference.CandidateFind.lookupSize - 48)
  unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset
    Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize
  omega

theorem slot_metadata_table {a : Authority} {initial : Cpu} (entry : Entry a initial)
    {index : Nat} (bound : index < capacity) (j : Nat) (hj : j < 8) :
    (tableLoan initial).Contains (slot initial index + 104#64 + BitVec.ofNat 64 j) := by
  have inside := offset_in (slotExtentValid entry bound (by decide : 112 ≤ 112)) (i := 104 + j) (by change 104 + j < 112; omega)
  apply slotExtentTable entry bound (by decide : 112 ≤ 112)
  change (⟨slot initial index, 112⟩ : Region).Contains (slot initial index + BitVec.ofNat 64 (104 + j)) at inside
  rw [BitVec.add_assoc, show (104#64 : Address) = BitVec.ofNat 64 104 from rfl, ← BitVec.ofNat_add]
  exact inside

theorem clearMetadata {a : Authority} {initial s : Cpu} {index : Nat}
    (entry : Entry a initial) (ready : PlaceReturned initial s index) (bound : index < capacity) :
    let t := writeWord s (slot initial index + 104#64) 0 (sitePC initial.rip 56)
    Replay initial.rip (continuation initial) s [writeEvent initial.rip 55 (slot initial index + 104#64)] t ∧
      MutableCursor initial 56 t := by
  have inside : ∀ j < 8, (tableLoan initial).Contains (s.regs.get .r14 + 104#64 + BitVec.ofNat 64 j) := by
    intro j hj
    simpa [Regs.get, ready.slotReg] using slot_metadata_table entry bound j hj
  have result := ready.cursor.clearAt (j := 56) entry .r14 104 8 rfl (by decide) inside
  simpa [Regs.get, ready.slotReg] using result

end Discv5.CandidateInsert.X86_64
