import X86.Theorems
import Models.Discv5ByteEqualX86_64
import Proofs.Discv5ByteEqual

namespace Discv5.Model.ByteEqual.X86_64

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private def execute (ops : List Instr) (state : Cpu) : Cpu :=
  ops.foldl (fun cpu instruction => step instruction cpu) state

private def setup : List Instr := instructions.take 2
private def guard : List Instr := (instructions.drop 2).take 2
private def byteLoads : List Instr := (instructions.drop 4).take 2
private def accumulateAndAdvance : List Instr := (instructions.drop 6).take 4
private def back : List Instr := (instructions.drop 10).take 1
private def finish : List Instr := instructions.drop 11

private theorem trunc_byte (sz : Size) (small : 8 ≤ sz.bits) (byte : BitVec 8) :
    Value.trunc sz (byte.setWidth 64) = byte.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  change (Value.trunc sz (byte.setWidth 64)).getLsbD i = (byte.setWidth 64).getLsbD i
  rw [Value.trunc_getLsbD]
  by_cases inside : i < 8
  · rw [decide_eq_true (show i < sz.bits by omega), Bool.and_true]
  · simp [BitVec.getLsbD_of_ge byte i (by omega)]

private theorem low_byte_overwrite (a b : BitVec 8) :
    Value.writeView .b (a.setWidth 64) (b.setWidth 64) = b.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  change (Value.writeView .b (a.setWidth 64) (b.setWidth 64)).getLsbD i = (b.setWidth 64).getLsbD i
  rw [Value.writeView_getLsbD_b]
  by_cases inside : i < 8
  · rw [if_pos inside]
  · simp [inside, BitVec.getLsbD_of_ge a i (by omega), BitVec.getLsbD_of_ge b i (by omega)]

private theorem write_d_byte (old : Val) (b : BitVec 8) :
    Value.writeView .d old (b.setWidth 64) = b.setWidth 64 :=
  trunc_byte .d (by decide) b

private theorem read_byte (mem : Mem) (address : BitVec 64) :
    mem.readSize .b address = (mem.read address).setWidth 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes]

theorem setup_effect (s : Cpu) (running : s.ms = none) :
    let final := execute setup s
    final.regs = { s.regs with rax := 0#64, r8 := 0#64 } ∧
      final.rip = s.rip + 5#64 ∧ final.mem = s.mem ∧ final.ms = none := by
  simp [setup, instructions, execute, step, Cpu.stopped, Op.lockIllegal, running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Regs.get, Regs.set, Value.writeView,
    Value.trunc, BitVec.add_assoc]

theorem guard_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip + 24#64) = true) :
    let final := execute guard s
    final.regs = s.regs ∧ final.mem = s.mem ∧ final.ms = none ∧
      final.rip = if s.regs.rdx = 0#64 then s.rip + 24#64 else s.rip + 5#64 := by
  by_cases zero : s.regs.rdx = 0#64
  <;> simp [guard, instructions, execute, step, Cpu.stopped, Op.lockIllegal, running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRip, Cpu.setRipChecked, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero,
    BitVec.add_assoc, zero, target]

theorem byte_loads_effect (s : Cpu) (running : s.ms = none) :
    let a := s.mem.read s.regs.rdi
    let b := s.mem.read s.regs.rsi
    let final := execute byteLoads s
    final.regs = { s.regs with rcx := (a ^^^ b).setWidth 64 } ∧
      final.rip = s.rip + 5#64 ∧ final.mem = s.mem ∧ final.ms = none := by
  simp [byteLoads, instructions, execute, step, Cpu.stopped, Op.lockIllegal, running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.readMem, Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Regs.get, Regs.set, Ea.addr, Ea.offset,
    Value.zext, write_d_byte, read_byte, trunc_byte .b (by decide), ← BitVec.setWidth_xor,
    low_byte_overwrite, BitVec.add_assoc]

theorem accumulate_and_advance_effect (s : Cpu) (running : s.ms = none) :
    let final := execute accumulateAndAdvance s
    final.regs =
      { s.regs with
        r8 := s.regs.r8 ||| s.regs.rcx
        rdi := s.regs.rdi + 1
        rsi := s.regs.rsi + 1
        rdx := s.regs.rdx - 1 } ∧
      final.rip = s.rip + 12#64 ∧ final.mem = s.mem ∧ final.ms = none := by
  simp [accumulateAndAdvance, instructions, execute, step, Cpu.stopped, Op.lockIllegal, running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Regs.get, Regs.set, Flags.addResult, Flags.subResult,
    BitVec.add_assoc]

theorem back_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip - 22#64) = true) :
    let final := execute back s
    final.regs = s.regs ∧ final.rip = s.rip - 22#64 ∧
      final.mem = s.mem ∧ final.ms = none := by
  have destination : s.rip + BitVec.ofNat 64 2 + (-24#64) = s.rip - 22#64 := by
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have canonicalJump : canonical (s.rip + BitVec.ofNat 64 2 + (-24#64)) = true :=
    destination.symm ▸ target
  have jump : execute back s = { s with rip := s.rip - 22#64 } := by
    change step ⟨.jmp (.rel (-24#64)), 2⟩ s = _
    rw [step_jmp_rel (-24#64) running canonicalJump, destination]
  simp [jump, running]

theorem finish_effect (s : Cpu) (running : s.ms = none) (accumulator : s.regs.rax = 0#64)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let final := execute finish s
    final.regs = { s.regs with rax := if s.regs.r8 = 0#64 then 1 else 0, rsp := s.regs.rsp + 8 } ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.mem = s.mem ∧ final.ms = none := by
  by_cases zero : s.regs.r8 = 0#64
  <;> simp [finish, instructions, execute, step, Cpu.stopped, Op.lockIllegal, running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.readMem, Cpu.setFlags, Cpu.undefBit, Cpu.setRip, Regs.get, Regs.set, Cc.eval,
    Flags.logic, Flags.fromResult, Value.isZero, Value.writeView, target, accumulator, zero]
  <;> rfl

private def round (s : Cpu) : Cpu :=
  execute back (execute accumulateAndAdvance (execute byteLoads (execute guard s)))

private theorem round_effect (s : Cpu) (running : s.ms = none)
    (nonzero : s.regs.rdx ≠ 0#64)
    (loopTarget : canonical s.rip = true)
    (exitTarget : canonical (s.rip + 24#64) = true) :
    let final := round s
    let difference := (s.mem.read s.regs.rdi ^^^ s.mem.read s.regs.rsi).setWidth 64
    final.regs =
      { s.regs with
        rcx := difference
        r8 := s.regs.r8 ||| difference
        rdi := s.regs.rdi + 1
        rsi := s.regs.rsi + 1
        rdx := s.regs.rdx - 1 } ∧
      final.rip = s.rip ∧ final.mem = s.mem ∧ final.ms = none := by
  let gate := execute guard s
  let loaded := execute byteLoads gate
  let advanced := execute accumulateAndAdvance loaded
  obtain ⟨gateRegs, gateMem, gateLive, gateIP⟩ := guard_effect s running exitTarget
  obtain ⟨loadRegs, loadIP, loadMem, loadLive⟩ := byte_loads_effect gate gateLive
  obtain ⟨nextRegs, nextIP, nextMem, nextLive⟩ := accumulate_and_advance_effect loaded loadLive
  have backToHead : advanced.rip - 22#64 = s.rip := by
    change (execute accumulateAndAdvance loaded).rip - 22#64 = _
    rw [nextIP, loadIP, gateIP, if_neg nonzero]
    rw [BitVec.add_assoc, BitVec.add_assoc]
    change s.rip + 22#64 - 22#64 = _
    exact BitVec.add_sub_cancel s.rip 22#64
  have jump := back_effect advanced nextLive (backToHead.symm ▸ loopTarget)
  obtain ⟨backRegs, backIP, backMem, backLive⟩ := jump
  dsimp only
  change (execute back advanced).regs = _ ∧ _
  refine ⟨?_, backIP.trans backToHead, backMem.trans (nextMem.trans (loadMem.trans gateMem)), backLive⟩
  rw [backRegs, nextRegs, loadRegs, gateRegs, gateMem]

private def loop : Nat → Cpu → Cpu
  | 0, state => execute finish (execute guard state)
  | n + 1, state => loop n (round state)

private def sameBytes (memory : Mem) (left right : Val) (count : Nat) : Prop :=
  ∀ i, i < count →
    memory.read (left + BitVec.ofNat 64 i) = memory.read (right + BitVec.ofNat 64 i)

private theorem extend_eq_zero (b : BitVec 8) : b.setWidth 64 = 0#64 ↔ b = 0#8 := by
  constructor
  · intro h
    have truncated := congrArg (BitVec.setWidth 8) h
    change (b.setWidth 64).setWidth 8 = 0#8 at truncated
    rwa [BitVec.setWidth_setWidth (by decide), BitVec.setWidth_eq] at truncated
  · intro h
    subst b
    rfl

private theorem address_next (base : Val) (i : Nat) :
    base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i + 1) := by
  rw [Nat.add_comm, BitVec.ofNat_add, BitVec.add_assoc]

private theorem same_bytes_succ (memory : Mem) (a b : Val) (n : Nat) :
    sameBytes memory a b (n + 1) ↔
      memory.read a = memory.read b ∧ sameBytes memory (a + 1#64) (b + 1#64) n := by
  constructor
  · intro all
    refine ⟨by simpa using all 0 (by omega), ?_⟩
    intro i bound
    rw [address_next, address_next]
    exact all (i + 1) (by omega)
  · rintro ⟨head, tail⟩ i bound
    cases i with
    | zero => simpa using head
    | succ i => simpa only [address_next] using tail i (by omega)

private def saved (regs : Regs) : Regs :=
  { regs with
    rax := 0
    rcx := 0
    rdx := 0
    rdi := 0
    rsi := 0
    r8 := 0
    rsp := 0 }

private theorem loop_effect (s : Cpu) (n : Nat) (running : s.ms = none)
    (counter : s.regs.rdx.toNat = n) (zeroRax : s.regs.rax = 0#64)
    (loopTarget : canonical s.rip = true)
    (exitTarget : canonical (s.rip + 24#64) = true)
    (returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    letI := Classical.propDecidable
    let final := loop n s
    final.regs.rax =
      (if s.regs.r8 = 0#64 ∧ sameBytes s.mem s.regs.rdi s.regs.rsi n then 1 else 0) ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8 ∧
      final.mem = s.mem ∧ final.ms = none ∧ saved final.regs = saved s.regs := by
  letI := Classical.propDecidable
  induction n generalizing s with
  | zero =>
    let gate := execute guard s
    have regs := (guard_effect s running exitTarget).1
    have mem := (guard_effect s running exitTarget).2.1
    have live := (guard_effect s running exitTarget).2.2.1
    have zero : s.regs.rax = 0#64 := zeroRax
    have target : canonical (gate.mem.readSize .q gate.regs.rsp) = true := by
      change canonical ((execute guard s).mem.readSize .q (execute guard s).regs.rsp) = true
      rw [mem, regs]
      exact returnTarget
    have accumulator : gate.regs.rax = 0#64 := by
      change (execute guard s).regs.rax = _
      rw [regs, zero]
    obtain ⟨finalRegs, finalIP, finalMem, finalLive⟩ := finish_effect gate live accumulator target
    rw [loop]
    simp [finalRegs, finalIP, finalMem, finalLive, regs, mem, sameBytes, saved, gate]
  | succ n ih =>
    have nonzero : s.regs.rdx ≠ 0#64 := by
      intro zero
      rw [zero] at counter
      exact Nat.succ_ne_zero n counter.symm
    let next := round s
    obtain ⟨regs, ip, mem, live⟩ := round_effect s running nonzero loopTarget exitTarget
    have nextCount : next.regs.rdx.toNat = n := by
      change (round s).regs.rdx.toNat = _
      rw [regs]
      change (s.regs.rdx - 1#64).toNat = n
      rw [BitVec.toNat_sub_of_le]
      · simp [counter]
      · simp [BitVec.le_def, counter]
    have nextRax : next.regs.rax = 0#64 := by change (round s).regs.rax = _; simpa [regs] using zeroRax
    have nextLoop : canonical next.rip = true := by change canonical (round s).rip = true; rwa [ip]
    have nextExit : canonical (next.rip + 24#64) = true := by
      change canonical ((round s).rip + 24#64) = true
      rwa [ip]
    have nextReturn : canonical (next.mem.readSize .q next.regs.rsp) = true := by
      change canonical ((round s).mem.readSize .q (round s).regs.rsp) = true
      rwa [mem, regs]
    obtain ⟨value, returned, stack, memory, runningFinal, registerFrame⟩ :=
      ih next live nextCount nextRax nextLoop nextExit nextReturn
    change (loop n next).regs.rax = _ ∧ _
    change (round s).mem = _ at mem
    change (loop n (round s)).regs.rax = _ at value
    simp only [next, regs, mem, BitVec.or_eq_zero_iff, extend_eq_zero, BitVec.xor_eq_zero_iff] at value
    have result : (loop n next).regs.rax =
        (if s.regs.r8 = 0#64 ∧ sameBytes s.mem s.regs.rdi s.regs.rsi (n + 1) then 1 else 0) := by
      simpa [same_bytes_succ, and_assoc] using value
    refine ⟨result, ?_, ?_, memory.trans mem, runningFinal, ?_⟩
    · simpa only [next, mem, regs] using returned
    · simpa only [next, regs] using stack
    · simpa only [next, regs, saved] using registerFrame

/-- Execute the decoded x86-64 instruction schedule, with its loop count taken from RDX. -/
def executeCall (initial : Cpu) : Cpu :=
  loop initial.regs.rdx.toNat (execute setup initial)

/-- The decoded schedule computes the reference comparison and returns through the caller's
stack word. The pinned ISA memory model is total, so mapping and access permission must be
established separately when using this theorem for an actual machine invocation. -/
theorem executeCall_effect (initial : Cpu) (running : initial.ms = none)
    (loopTarget : canonical (initial.rip + 5#64) = true)
    (exitTarget : canonical (initial.rip + 29#64) = true)
    (returnTarget : canonical (initial.mem.readSize .q initial.regs.rsp) = true) :
    let count := initial.regs.rdx.toNat
    let final := executeCall initial
    final.regs.rax = Reference.byteEqual
      (fun i => initial.mem.read (initial.regs.rdi + BitVec.ofNat 64 i))
      (fun i => initial.mem.read (initial.regs.rsi + BitVec.ofNat 64 i)) count ∧
      final.rip = initial.mem.readSize .q initial.regs.rsp ∧ final.regs.rsp = initial.regs.rsp + 8 ∧
      final.mem = initial.mem ∧ final.ms = none ∧ saved final.regs = saved initial.regs := by
  classical
  let start := execute setup initial
  obtain ⟨regs, ip, mem, live⟩ := setup_effect initial running
  have count : start.regs.rdx.toNat = initial.regs.rdx.toNat := by
    change (execute setup initial).regs.rdx.toNat = _
    rw [regs]
  have zeroRax : start.regs.rax = 0#64 := by
    change (execute setup initial).regs.rax = _
    rw [regs]
  have startLoop : canonical start.rip = true := by
    change canonical (execute setup initial).rip = true
    rwa [ip]
  have startExit : canonical (start.rip + 24#64) = true := by
    change canonical ((execute setup initial).rip + 24#64) = true
    rw [ip, BitVec.add_assoc]
    exact exitTarget
  have startReturn : canonical (start.mem.readSize .q start.regs.rsp) = true := by
    change canonical ((execute setup initial).mem.readSize .q (execute setup initial).regs.rsp) = true
    rwa [mem, regs]
  have result := loop_effect start _ live count zeroRax startLoop startExit startReturn
  simpa only [executeCall, start, regs, mem, sameBytes, Reference.byteEqual, List.all_eq_true,
    List.mem_range, beq_iff_eq, eq_self, true_and, saved] using result

private def siteAt (offset : Nat) : Option (Fin 14) :=
  (List.finRange 14).find? (fun site => offsets[site.val]! == offset)

private def codeBytes (memory : Mem) (address : Val) (width : Nat) : List UInt8 :=
  (List.range width).map (fun i => UInt8.ofBitVec (memory.read (address + BitVec.ofNat 64 i)))

private def siteBytes (site : Fin 14) : List UInt8 :=
  (Image.x86_64Bytes.drop offsets[site.val]!).take instructions[site.val]!.len

/-- The model memory contains every byte of every instruction at the relocated address.
The modeled memory contains values and the caller must independently establish execute access. -/
def ImageLoaded (base : Val) (memory : Mem) : Prop :=
  ∀ site : Fin 14,
    codeBytes memory (base + BitVec.ofNat 64 offsets[site.val]!) instructions[site.val]!.len =
      siteBytes site

/-- Decode the live bytes of the instruction at the current instruction pointer. -/
def fetch (base : Val) (s : Cpu) : Option Instr := do
  let site ← siteAt (s.rip - base).toNat
  decode (codeBytes s.mem s.rip instructions[site.val]!.len)

private theorem check_sites : ∀ site : Fin 14,
    siteAt offsets[site.val]! = some site ∧ offsets[site.val]! < 2 ^ 64 ∧
      decode (siteBytes site) = some instructions[site.val]! := by
  decide +kernel

theorem fetch_instruction {base : Val} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (site : Fin 14) (here : s.rip = base + BitVec.ofNat 64 offsets[site.val]!) :
    fetch base s = some instructions[site.val]! := by
  obtain ⟨found, inside, identified⟩ := check_sites site
  have relative : (s.rip - base).toNat = offsets[site.val]! := by
    rw [here, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt inside]
  unfold fetch
  rw [relative, found]
  change decode (codeBytes s.mem s.rip instructions[site.val]!.len) = _
  rw [here, loaded site, identified]

end Discv5.Model.ByteEqual.X86_64
