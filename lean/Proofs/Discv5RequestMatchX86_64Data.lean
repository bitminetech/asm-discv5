import Proofs.Discv5RequestMatchX86_64Step

namespace Discv5.RequestMatch.X86_64

open X86 Discv5.Baseline

private theorem relative_offset (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).offset s pc = s.regs.get r + delta := by
  simp [Ea.offset, relative]

private theorem relative_addr (s : Cpu) (r : GPR) (delta pc : Address) :
    (relative r delta).addr s pc = s.regs.get r + delta :=
  relative_offset s r delta pc

def readEvent (base : Address) (i : Site) (addr : Address) (width : Nat) : Access :=
  ⟨sitePC base i, (instructionAt i).len, some (addr, width), none⟩

theorem Cursor.loadAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.mem (relative src delta)), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let addr := s.regs.get src + delta
    let t := movePC s dst (s.mem.readSize .q addr) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 8] t ∧ Cursor initial j t := by
  dsimp only
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_mov_reg_mem .q dst _ start.live rfl, relative_addr,
        start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q]
  · unfold readEvent
    rw [op]
    simp only [observe, relative_addr, start.pc]

theorem Cursor.leaAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.lea .q dst (relative src delta), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (s.regs.get src + delta) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  dsimp only
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_lea .q dst _ start.live rfl, relative_offset,
        start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

def cmpByte (s : Cpu) (addr pc : Address) : Cpu :=
  {s with flags := Flags.sub .b (s.mem.readSize .b addr) 0 s.flags, rip := pc}

private theorem readSize_byte (m : Mem) (p : Address) :
    m.readSize .b p = (m.read p).setWidth 64 := by
  change ((0#64 <<< 8) ||| (m.read p).setWidth 64) = _
  simp

private theorem sub_byte_zero (b : BitVec 8) (f : Flags) :
    (Flags.sub .b (b.setWidth 64) 0 f).zf = (b == 0#8) := by
  change ((b.setWidth 64 - 0#64) &&& 255#64 &&& 255#64 == 0#64) = (b == 0#8)
  rw [BitVec.sub_zero, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  have mask : b.setWidth 64 &&& 255#64 = b.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    change ((b.setWidth 64).toNat &&& (2^8 - 1)) = (b.setWidth 64).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have fits : b.toNat < 2^64 := Nat.lt_of_lt_of_le b.isLt (by decide)
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt b.isLt]
  rw [mask, mask]
  constructor
  · intro h
    have small := congrArg (BitVec.setWidth 8) h
    change (b.setWidth 64).setWidth 8 = (0#64).setWidth 8 at small
    rw [BitVec.setWidth_setWidth (by decide : ¬ (64 < 8 ∧ 64 < 8)), BitVec.setWidth_eq, BitVec.setWidth_zero] at small
    exact small
  · intro h
    subst b
    rfl

theorem Cursor.cmpAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.bin .cmp .b (.mem (relative src delta)) (.imm 0), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let addr := s.regs.get src + delta
    let t := cmpByte s addr (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 1] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.mem.read addr == 0#8) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact (start.scalar (j := j) (t := cmpByte s (s.regs.get src + delta) (sitePC initial.rip j))
      entry (by rw [op, step_cmp_mem_imm .b _ 0 start.live rfl, relative_addr, start.pc, site_add _ i j _ next]; rfl)
      rfl rfl rfl (by unfold readEvent; rw [op]; simp only [observe, relative_addr, start.pc])).1
  · exact ⟨rfl, start.live, start.frame, start.stable⟩
  · unfold cmpByte
    rw [readSize_byte]
    exact sub_byte_zero _ _

def testRax (s : Cpu) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.rax (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.testAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (op : instructionAt i = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := testRax s (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.regs.rax == 0#64) := by
  have effect : step (instructionAt i) s = testRax s (sitePC initial.rip j) := by
    rw [op, step_test_reg_reg .q .rax .rax start.live, start.pc, site_add _ i j 3#64 next]
    simp [testRax, Cpu.getReg, Regs.get]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.frame, start.stable⟩,
    by simp [testRax, Flags.logic, Flags.fromResult, Value.isZero]⟩

def decRegister (s : Cpu) (r : GPR) (pc : Address) : Cpu :=
  {s with
    regs := s.regs.set r (s.regs.get r - 1)
    flags := Flags.dec .q (s.regs.get r) s.flags
    rip := pc}

theorem Cursor.decAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (r : GPR) (op : instructionAt i = ⟨.un .dec .q (.reg r), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := decRegister s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.regs.get r == 1#64) := by
  have effect : step (instructionAt i) s = decRegister s r (sitePC initial.rip j) := by
    rw [op, step_dec_reg .q r start.live, start.pc, site_add _ i j 3#64 next]
    simp [decRegister, Cpu.getReg, Flags.subResult, Value.writeView_q]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.frame, start.stable⟩,
    Discv5.IPLAN.X86_64.sub_zf_q _ _ _⟩

theorem Cursor.zeroAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (op : instructionAt i = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 2#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := Discv5.ENREndpoint.X86_64.xorState s (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  dsimp only
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_xor_reg_reg .d .rax .rax start.live, start.pc, site_add _ i j 2#64 next]
    simp [Discv5.ENREndpoint.X86_64.xorState, Value.trunc, Value.writeView]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 2, none, none⟩ : Access)) start.pc

theorem Cursor.loadByteAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.movx .zero .d .b dst (.mem (relative src delta)), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let addr := s.regs.get src + delta
    let t := movePC s dst ((s.mem.read addr).zeroExtend 64) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 1] t ∧ Cursor initial j t := by
  dsimp only
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_movx_memsrc .zero .d .b dst _ start.live rfl, relative_addr,
        start.pc, site_add _ i j _ next]
    simp only [Cpu.readMem, readSize_byte, movePC]
    have value (b : BitVec 8) (old : Address) :
        Value.writeView .d old (Value.zext .b (b.setWidth 64)) = b.zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq
      unfold Value.writeView Value.zext Value.trunc
      have h : b.toNat < 2^64 := Nat.lt_of_lt_of_le b.isLt (by decide)
      change (((b.setWidth 64).toNat &&& (2^8 - 1)) &&& (2^32 - 1)) = (b.setWidth 64).toNat
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt b.isLt]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt (by decide))
    rw [value]
  · unfold readEvent
    rw [op]
    simp only [observe, relative_addr, start.pc]

def compareQ (s : Cpu) (lhs rhs pc : Address) : Cpu :=
  {s with flags := Flags.sub .q lhs rhs s.flags, rip := pc}

theorem Cursor.cmpRegisters {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (left right : GPR) (len : Nat)
    (op : instructionAt i = ⟨.bin .cmp .q (.reg left) (.reg right), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := compareQ s (s.regs.get left) (s.regs.get right) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
      Cursor initial j t ∧ t.flags.zf = (s.regs.get left == s.regs.get right) := by
  have effect : step (instructionAt i) s = compareQ s (s.regs.get left) (s.regs.get right) (sitePC initial.rip j) := by
    rw [op, step_cmp_reg_reg .q left right start.live, start.pc, site_add _ i j _ next]
    simp [compareQ, Cpu.getReg]
  have observation : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect observation, ⟨rfl, start.live, start.frame, start.stable⟩,
    Discv5.IPLAN.X86_64.sub_zf_q _ _ _⟩

theorem Cursor.cmpWord {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (lhs src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.bin .cmp .q (.reg lhs) (.mem (relative src delta)), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let addr := s.regs.get src + delta
    let t := compareQ s (s.regs.get lhs) (s.mem.readSize .q addr) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 8] t ∧
      Cursor initial j t ∧ t.flags.zf = (s.regs.get lhs == s.mem.readSize .q addr) := by
  let addr := s.regs.get src + delta
  have native : step ⟨.bin .cmp .q (.reg lhs) (.mem (relative src delta)), len⟩ s =
      compareQ s (s.regs.get lhs) (s.mem.readSize .q addr) (s.rip + BitVec.ofNat 64 len) := by
    simp [step, Cpu.stopped, start.live, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip,
      compareQ, addr, relative, Ea.offset]
  have effect : step (instructionAt i) s =
      compareQ s (s.regs.get lhs) (s.mem.readSize .q addr) (sitePC initial.rip j) := by
    rw [op, native, start.pc, site_add _ i j _ next]
  have observation : observe s (instructionAt i) = readEvent initial.rip i addr 8 := by
    unfold readEvent
    rw [op]
    simp only [observe, relative_addr, start.pc, addr]
  exact ⟨start.instruction entry effect observation, ⟨rfl, start.live, start.frame, start.stable⟩,
    Discv5.IPLAN.X86_64.sub_zf_q _ _ _⟩

end Discv5.RequestMatch.X86_64
