import Proofs.Discv5RequestMessageX86_64Step

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spills spillAddress offset_in read_word_unchanged writeN_outside)

set_option maxRecDepth 14000
set_option linter.unusedSimpArgs false

def initialized (s : Cpu) : Mem := (spills s 6).writeSize .b (source s) 136

def prepareTrace (s : Cpu) : List Access :=
  prologueTrace s 6 ++ [event s.rip 6, event s.rip 7, event s.rip 8, event s.rip 9,
    writeEvent s.rip 10 (source s) 1, event s.rip 11, readEvent s.rip 12 (request s + 104#64) 8, event s.rip 13]

structure StoreReady (s t : Cpu) : Prop where
  cursor : Cursor s 14 t
  sp : t.regs.rsp = spillAddress s 7
  dst : t.regs.rdi = source s + 1#64
  data : t.regs.rsi = requestIdValue s
  width : t.regs.rdx = 8#64
  scratchReg : t.regs.r15 = scratch s
  requestReg : t.regs.rbx = request s
  fromTemp : t.regs.rbp = source s
  memory : t.mem = initialized s

theorem source_nat {a : Authority} {s : Cpu} (entry : Entry a s) :
    (source s).toNat = (scratch s).toNat + 11016 := by
  have fit := entry.scratchValid
  change (scratch s).toNat + 11016 + 37 < 2^64 at fit
  change (scratch s + 11016#64).toNat = _
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (by change (scratch s).toNat + 11016 < 2^64; omega)

theorem temporary_valid {a : Authority} {s : Cpu} (entry : Entry a s) : (temporary s).Valid := by
  change (source s).toNat + 37 ≤ 2^64
  rw [source_nat entry]
  exact Nat.le_of_lt entry.scratchValid

theorem temp_point {a : Authority} {s : Cpu} (entry : Entry a s)
    (off width index : Nat) (fit : off + width ≤ 37) (within : index < width) :
    (temporary s).Contains (source s + BitVec.ofNat 64 off + BitVec.ofNat 64 index) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (temporary_valid entry) (show off + index < 37 by omega)

theorem StackFrame.tempWrite {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s)
    (frame : StackFrame s m) (width : Size) (off : Nat) (value : Address) (fits : off + width.bytes ≤ 37) :
    StackFrame s (m.writeSize width (source s + BitVec.ofNat 64 off) value) := by
  have stable (p : Address) (outside : ¬(temporary s).Contains p) :
      (m.writeSize width (source s + BitVec.ofNat 64 off) value).read p = m.read p := by
    unfold Mem.writeSize
    apply writeN_outside
    intro index hit equal
    exact outside (equal ▸ temp_point entry off width.bytes index fits hit)
  refine ⟨fun p out => (stable p (fun inside => out ⟨temporary s, by simp [writeRegions], inside⟩)).trans
    (frame.outside p out), ?_⟩
  intro i hi
  rw [← frame.saved i hi]
  apply read_word_unchanged
  intro j hj
  apply stable
  exact entry.temporarySeparate (stack s) (by simp) _ (slot_inside entry (by omega) (by omega) hj)

def writeAt (s : Cpu) (width : Size) (address value pc : Address) : Cpu :=
  {s with mem := s.mem.writeSize width address value, rip := pc}

theorem Cursor.initialize {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (start : Cursor initial 10 s) (dst : s.regs.rbp = source initial) :
    let t := writeAt s .b (source initial) 136 (sitePC initial.rip 11)
    Replay initial.rip (continuation initial) s [writeEvent initial.rip 10 (source initial) 1] t ∧ Cursor initial 11 t := by
  have frame : StackFrame initial (s.mem.writeSize .b (source initial) 136) := by
    simpa only [BitVec.add_zero] using start.frame.tempWrite entry .b 0 136 (by decide)
  refine ⟨start.instruction entry ?_ ?_, rfl, start.live, frame, start.stable⟩
  · change step ⟨.mov .b (.mem (relative .rbp 0#64)) (.imm 136), 4⟩ s = _
    have lock : (Op.mov .b (.mem (relative .rbp 0#64)) (.imm 136)).lockIllegal = false := rfl
    have addr (pc : Address) : (relative .rbp 0#64).addr s pc = source initial := by
      simp [Ea.addr, Ea.offset, relative, MsgFinish.X86_64.relative, Regs.get, dst]
    simp [step, Cpu.stopped, start.live, lock, Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem,
      Value.trunc, Size.mask, addr, start.pc, site_add _ 10 11 4#64 rfl, writeAt, Cpu.writeMem, Cpu.setRip,
      show (relative .rbp 0#64).lock = false from rfl]
  · change (⟨s.rip, 4, none, some ((relative .rbp 0#64).addr s (s.rip + 4#64), 1)⟩ : Access) = _
    have loc : (relative .rbp 0#64).addr s (s.rip + 4#64) = source initial := by
      simp [Ea.addr, Ea.offset, relative, MsgFinish.X86_64.relative, Regs.get, dst]
    rw [loc, start.pc]
    rfl

theorem load_request_id {a : Authority} {s : Cpu} (entry : Entry a s) {m : Mem} (frame : Frame s m) :
    m.readSize .q (request s + 104#64) = requestIdValue s := by
  apply read_word_unchanged
  intro i hi
  apply frame
  apply stable_outside entry (r := requestLoan s) (by simp [readRegions])
  rw [BitVec.add_assoc, show 104#64 = BitVec.ofNat 64 104 from rfl, ← BitVec.ofNat_add]
  exact offset_in (entry.inputsValid _ (by simp [readRegions])) (show 104 + i < 146 by omega)

theorem prepare {a : Authority} {s : Cpu} (entry : Entry a s) :
    ∃ t, Replay s.rip (continuation s) s (prepareTrace s) t ∧ StoreReady s t := by
  have c6 : Cursor s 6 (afterPush s 6) := ⟨rfl, entry.running, StackFrame.initial entry, rfl⟩
  obtain ⟨h6, c7⟩ := c6.arithmeticAt (j := 7) entry .sub (.inr rfl) .rsp 8 4 rfl rfl
  obtain ⟨h7, c8⟩ := c7.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨h8, c9⟩ := c8.moveAt (j := 9) entry .rbx .rsi 3 rfl rfl
  obtain ⟨h9, c10⟩ := c9.leaAt (j := 10) entry .rbp .r15 11016 7 rfl rfl
  obtain ⟨h10, c11⟩ := c10.initialize entry rfl
  obtain ⟨h11, c12⟩ := c11.leaAt (j := 12) entry .rdi .rbp 1 4 rfl rfl
  have identifier := load_request_id entry c12.frame.outside
  obtain ⟨h12, c13⟩ := c12.loadAt (j := 13) entry .rsi .rbx 104 4 rfl rfl
  obtain ⟨h13, c14⟩ := c13.moveImmAt (j := 14) entry .rdx 8 rfl rfl
  have trace := h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12.append h13))))))
  refine ⟨_, (pushes entry 6 (by decide)).append trace, ⟨c14, ?_, rfl, identifier, rfl, rfl, rfl, rfl, rfl⟩⟩
  exact Discv5.Bucket.X86_64.spill_one_less s 6

end Discv5.RequestMessage.X86_64
