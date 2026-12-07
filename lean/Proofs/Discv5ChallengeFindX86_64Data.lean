import Proofs.Discv5ChallengeFindX86_64Step

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline

set_option linter.unusedSimpArgs false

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

def cmpWord (s : Cpu) (addr pc : Address) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q addr) 0 s.flags, rip := pc}

private theorem sub_word_zero (v : BitVec 64) (f : Flags) :
    (Flags.sub .q v 0 f).zf = (v == 0#64) := by
  have mask (x : BitVec 64) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    mask]

theorem Cursor.cmpAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.bin .cmp .q (.mem (relative src delta)) (.imm 0), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let addr := s.regs.get src + delta
    let t := cmpWord s addr (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 8] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.mem.readSize .q addr == 0#64) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact (start.scalar (j := j) (t := cmpWord s (s.regs.get src + delta) (sitePC initial.rip j))
      entry (by rw [op, step_cmp_mem_imm .q _ 0 start.live rfl, relative_addr, start.pc, site_add _ i j _ next]; rfl)
      rfl rfl rfl (by unfold readEvent; rw [op]; simp only [observe, relative_addr, start.pc])).1
  · exact ⟨rfl, start.live, start.frame, start.stable⟩
  · unfold cmpWord
    exact sub_word_zero _ _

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

def testRegister (s : Cpu) (reg : GPR) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q (s.regs.get reg) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.testRegisterAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (reg : GPR) (op : instructionAt i = ⟨.bin .test .q (.reg reg) (.reg reg), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := testRegister s reg (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = ((s.regs.get reg) == 0#64) := by
  have effect : step (instructionAt i) s = testRegister s reg (sitePC initial.rip j) := by
    rw [op, step_test_reg_reg .q reg reg start.live, start.pc, site_add _ i j 3#64 next]
    simp [testRegister, Cpu.getReg, Regs.get]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.frame, start.stable⟩,
    by simp [testRegister, Flags.logic, Flags.fromResult, Value.isZero]⟩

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

def zeroRegister (s : Cpu) (r : GPR) (pc : Address) : Cpu :=
  {s with
    regs := s.regs.set r 0
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.zeroAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (r : GPR) (len : Nat)
    (op : instructionAt i = ⟨.bin .xor .d (.reg r) (.reg r), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := zeroRegister s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  dsimp only
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_xor_reg_reg .d r r start.live, start.pc, site_add _ i j _ next]
    simp [zeroRegister, Value.trunc, Value.writeView, Cpu.getReg]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

def increment (s : Cpu) (r : GPR) (pc : Address) : Cpu :=
  {s with regs := s.regs.set r (s.regs.get r + 1), flags := Flags.inc .q (s.regs.get r) s.flags, rip := pc}

theorem Cursor.incAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (r : GPR) (op : instructionAt i = ⟨.un .inc .q (.reg r), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := increment s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
  · rw [op, step_inc_reg .q r start.live, start.pc, site_add _ i j 3#64 next]
    simp [increment, Cpu.getReg, Flags.addResult, Value.writeView_q]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc

def writeEvent (base : Address) (i : Site) (addr : Address) : Access :=
  ⟨sitePC base i, (instructionAt i).len, none, some (addr, 8)⟩

def writeWord (s : Cpu) (addr value pc : Address) : Cpu :=
  {s with mem := s.mem.writeSize .q addr value, rip := pc}

theorem Cursor.storeAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.mem (relative dst delta)) (.reg src), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (frame : StackFrame initial (s.mem.writeSize .q (s.regs.get dst + delta) (s.regs.get src))) :
    let t := writeWord s (s.regs.get dst + delta) (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [writeEvent initial.rip i (s.regs.get dst + delta)] t ∧
      Cursor initial j t := by
  refine ⟨start.instruction entry ?_ ?_, rfl, start.live, frame, start.stable⟩
  · rw [op, step_mov_mem_reg .q _ src start.live rfl, relative_addr, start.pc, site_add _ i j _ next]
    simp [writeWord, Cpu.getReg, Value.trunc, Size.mask, show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
  · unfold writeEvent
    rw [op]
    simp only [observe, relative_addr, start.pc]

theorem Cursor.clearAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (dst : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.mem (relative dst delta)) (.imm 0), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!)
    (frame : StackFrame initial (s.mem.writeSize .q (s.regs.get dst + delta) 0)) :
    let t := writeWord s (s.regs.get dst + delta) 0 (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [writeEvent initial.rip i (s.regs.get dst + delta)] t ∧
      Cursor initial j t := by
  refine ⟨start.instruction entry ?_ ?_, rfl, start.live, frame, start.stable⟩
  · rw [op]
    have lock : (Op.mov .q (.mem (relative dst delta)) (.imm 0)).lockIllegal = false := rfl
    simp only [step, Cpu.stopped, start.live, lock, Option.isSome_none, Bool.false_eq_true, if_false,
      Cpu.readOperand, Cpu.writeOperand, Value.trunc, Size.mask]
    rw [relative_addr, start.pc, site_add _ i j _ next]
    rfl
  · unfold writeEvent
    rw [op]
    simp only [observe, relative_addr, start.pc]

def rankFlags (s : Cpu) (left right pc : Address) : Cpu :=
  {s with flags := Flags.sub .q left right s.flags, rip := pc}

theorem Cursor.cmpMemoryAt {a : Authority} {initial s : Cpu} {i j : Site} (entry : Entry a initial)
    (start : Cursor initial i s) (r src : GPR) (delta : Address) (len : Nat) (memLeft : Bool)
    (op : instructionAt i = if memLeft then ⟨.bin .cmp .q (.mem (relative src delta)) (.reg r), len⟩
      else ⟨.bin .cmp .q (.reg r) (.mem (relative src delta)), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let addr := s.regs.get src + delta
    let word := s.mem.readSize .q addr
    let v := s.regs.get r
    let t := if memLeft then rankFlags s word v (sitePC initial.rip j)
      else rankFlags s v word (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [readEvent initial.rip i addr 8] t ∧ Cursor initial j t := by
  cases memLeft
  · have form : instructionAt i = ⟨.bin .cmp .q (.reg r) (.mem (relative src delta)), len⟩ := op
    refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
    · rw [form]
      have lock : (Op.bin .cmp .q (.reg r) (.mem (relative src delta))).lockIllegal = false := rfl
      simp only [step, Cpu.stopped, start.live, lock, Option.isSome_none, Bool.false_eq_true, if_false,
        Cpu.readOperand, Cpu.getReg, Value.trunc, Size.mask, BitVec.and_allOnes]
      rw [relative_addr, start.pc, site_add _ i j _ next]
      simp [wellFormed2, Operand.isMem, Cpu.readMem, Cpu.setFlags, Cpu.setRip, rankFlags,
        show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
    · unfold readEvent
      rw [form]
      change (⟨s.rip, len, some ((relative src delta).addr s (s.rip + BitVec.ofNat 64 len), 8), none⟩ : Access) = _
      rw [relative_addr, start.pc]
  · have form : instructionAt i = ⟨.bin .cmp .q (.mem (relative src delta)) (.reg r), len⟩ := op
    refine start.scalar (j := j) entry ?_ rfl rfl rfl ?_
    · rw [form]
      have lock : (Op.bin .cmp .q (.mem (relative src delta)) (.reg r)).lockIllegal = false := rfl
      simp only [step, Cpu.stopped, start.live, lock, Option.isSome_none, Bool.false_eq_true, if_false,
        Cpu.readOperand, Cpu.getReg, Value.trunc, Size.mask, BitVec.and_allOnes]
      rw [relative_addr, start.pc, site_add _ i j _ next]
      simp [wellFormed2, Operand.isMem, Cpu.readMem, Cpu.setFlags, Cpu.setRip, rankFlags,
        show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]
    · unfold readEvent
      rw [form]
      change (⟨s.rip, len, some ((relative src delta).addr s (s.rip + BitVec.ofNat 64 len), 8), none⟩ : Access) = _
      rw [relative_addr, start.pc]

end Discv5.ChallengeFind.X86_64
