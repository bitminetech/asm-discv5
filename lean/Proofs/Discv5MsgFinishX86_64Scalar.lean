import Proofs.Discv5MsgFinishX86_64Memory

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem Cursor.subAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (dst src : GPR)
    (op : instructionAt i = ⟨.bin .sub .q (.reg dst) (.reg src), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := arithmetic s .sub dst (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_sub_reg_reg .q dst src start.live, start.pc, site_add _ i j 3#64 next]
    simp [arithmetic, Cpu.getReg, Value.writeView_q, Flags.subResult]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc

theorem Cursor.moveTag {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (start : Cursor initial 19 s) :
    let t := movePC s .rdx 192 (sitePC initial.rip 20)
    Replay initial.rip (continuation initial) s [event initial.rip 19] t ∧ Cursor initial 20 t := by
  refine start.scalar (j := 20) entry ?_ rfl rfl rfl ?_
  · change step ⟨.mov .d (.reg .rdx) (.imm 192), 5⟩ s = _
    rw [step_mov_reg_imm .d .rdx 192 start.live, start.pc, site_add _ 19 20 5#64 rfl]
    rfl
  · exact congrArg (fun p => (⟨p, 5, none, none⟩ : Access)) start.pc

private theorem relative_addr' (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).addr s pc = s.regs.get r + delta := by
  simp [Ea.addr, Ea.offset, relative]

def writeEvent (base : Address) (i : Site) (addr : Address) (width : Nat) : Access :=
  ⟨sitePC base i, (instructionAt i).len, none, some (addr, width)⟩

def writeAt (s : Cpu) (width : Size) (address value pc : Address) : Cpu :=
  {s with mem := s.mem.writeSize width address value, rip := pc}

theorem Cursor.storeImm {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (off len : Nat) (value : Address)
    (dst : s.regs.r12 = destination initial)
    (fit : off + 8 ≤ (output initial).size)
    (op : instructionAt i = ⟨.mov .q (.mem (relative .r12 (BitVec.ofNat 64 off))) (.imm value), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let address := destination initial + BitVec.ofNat 64 off
    let t := writeAt s .q address value (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [writeEvent initial.rip i address 8] t ∧ Cursor initial j t := by
  let addr := destination initial + BitVec.ofNat 64 off
  have frame := start.frame.writeSize entry .q off value fit
  refine ⟨start.instruction entry ?_ ?_, rfl, start.live, frame, start.stable⟩
  · rw [op]
    have lock : (Op.mov .q (.mem (relative .r12 (BitVec.ofNat 64 off))) (.imm value)).lockIllegal = false := rfl
    simp [step, Cpu.stopped, start.live, lock, Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem,
      Value.trunc, Size.mask, relative_addr', start.pc, site_add _ i j _ next, writeAt, Cpu.writeMem, Cpu.setRip,
      show s.regs.get .r12 = destination initial from dst,
      show (relative .r12 (BitVec.ofNat 64 off)).lock = false from rfl,
      show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
  · unfold writeEvent
    rw [op]
    simp only [observe, relative_addr', start.pc]
    change (⟨sitePC initial.rip i, len, none, some (s.regs.r12 + BitVec.ofNat 64 off, 8)⟩ : Access) = _
    rw [dst]

theorem Cursor.storeReg {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (width : Size) (r : GPR) (off len : Nat)
    (dst : s.regs.r12 = destination initial)
    (fit : off + width.bytes ≤ (output initial).size)
    (op : instructionAt i = ⟨.mov width (.mem (relative .r12 (BitVec.ofNat 64 off))) (.reg r), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let address := destination initial + BitVec.ofNat 64 off
    let t := writeAt s width address (s.getReg width r) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [writeEvent initial.rip i address width.bytes] t ∧ Cursor initial j t := by
  let addr := destination initial + BitVec.ofNat 64 off
  have frame := start.frame.writeSize entry width off (s.getReg width r) fit
  refine ⟨start.instruction entry ?_ ?_, rfl, start.live, frame, start.stable⟩
  · rw [op, step_mov_mem_reg width _ r start.live rfl, relative_addr', start.pc, site_add _ i j _ next]
    change writeAt s width (s.regs.r12 + BitVec.ofNat 64 off) _ _ = _
    rw [dst]
  · unfold writeEvent
    rw [op]
    simp only [observe, relative_addr', start.pc]
    change (⟨sitePC initial.rip i, len, none, some (s.regs.r12 + BitVec.ofNat 64 off, width.bytes)⟩ : Access) = _
    rw [dst]

end Discv5.MsgFinish.X86_64
