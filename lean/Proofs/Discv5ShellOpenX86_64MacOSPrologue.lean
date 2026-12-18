import Proofs.Discv5ShellOpenX86_64MacOSAccess

namespace Discv5.ShellOpen.X86_64.MacOS

open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Bucket.X86_64 (spillRegister spillAddress spill_one_less spills push_effect call_effect)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  {s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 offsets[n]!}

def pushInstruction (n : Nat) : Instr := ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩

def pushTrace (s : Cpu) : Nat → List Observation
  | 0 => []
  | n + 1 => pushTrace s n ++ [.user (observe (afterPush s n) (pushInstruction n))]

omit host in
private theorem push_decode (n : Nat) (fit : n < 6) :
    instruction (⟨n, by change n < 85; omega⟩ : Slot) = (pushInstruction n) ∧
    offsets[n]! + (pushInstruction n).len = offsets[n+1]! := by
  have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> rfl

theorem push_step {c flags} {g ep s} (e : Entry g ep s)
    (n : Nat) (fit : n < 6) :
    Replay c flags s.rip (continuation s) s.regs.rsp (afterPush s n)
      [.user (observe (afterPush s n) (pushInstruction n))] [] (afterPush s (n + 1)) := by
  let i : Slot := ⟨n, by change n < 85; omega⟩
  have live : (afterPush s n).ms = none := e.live
  obtain ⟨insn, offset⟩ := push_decode n fit
  have readReg : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have retired : step (pushInstruction n) (afterPush s n) = afterPush s (n + 1) := by
    change step ⟨.push .q (.reg (spillRegister n)), (pushInstruction n).len⟩ _ = _
    rw [push_effect _ _ _ live, readReg]
    have nextPC : (afterPush s n).rip + BitVec.ofNat 64 (pushInstruction n).len = (afterPush s (n + 1)).rip := by
      change s.rip + BitVec.ofNat 64 offsets[n]! + BitVec.ofNat 64 (pushInstruction n).len =
        s.rip + BitVec.ofNat 64 offsets[n+1]!
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rw [nextPC]
    change { (afterPush s n) with
      regs := { (afterPush s n).regs with rsp := spillAddress s n - 8#64 },
      mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
      rip := (afterPush s (n + 1)).rip } = _
    rw [spill_one_less]
    rfl
  exact ordinary_step e i _ insn live (spill_frame e n (by omega)) rfl retired

theorem pushes {c flags} {g ep s} (e : Entry g ep s)
    (n : Nat) (fit : n ≤ 6) :
    Replay c flags s.rip (continuation s) s.regs.rsp s (pushTrace s n) [] (afterPush s n) := by
  induction n with
  | zero =>
    have eq : afterPush s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [eq]
    exact .done _
  | succ n ih =>
    exact (ih (by omega)).append (push_step e n (by omega))

def allocInstruction : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 152), 7⟩
def inputInstruction : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
def contextInstruction : Instr := ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
def eventInstruction : Instr := ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
def reserved (s : Cpu) : Cpu := step allocInstruction (afterPush s 6)
def savedInput (s : Cpu) : Cpu := step inputInstruction (reserved s)
def savedContext (s : Cpu) : Cpu := step contextInstruction (savedInput s)
def savedEvent (s : Cpu) : Cpu := step eventInstruction (savedContext s)
theorem setup_facts {g ep s} (e : Entry g ep s) :
    (reserved s).ms = none ∧ (savedInput s).ms = none ∧ (savedContext s).ms = none ∧
    (savedEvent s).ms = none ∧
    (reserved s).rip = pcAt s.rip ⟨7, by decide⟩ ∧ (savedInput s).rip = pcAt s.rip ⟨8, by decide⟩ ∧
    (savedContext s).rip = pcAt s.rip ⟨9, by decide⟩ ∧ (savedEvent s).rip = pcAt s.rip ⟨10, by decide⟩ ∧
    (reserved s).mem = spills s 6 ∧ (savedInput s).mem = spills s 6 ∧
    (savedContext s).mem = spills s 6 ∧ (savedEvent s).mem = spills s 6 ∧
    (savedEvent s).regs.rbx = s.regs.rdi ∧ (savedEvent s).regs.rbp = s.regs.rsi ∧
    (savedEvent s).regs.r12 = s.regs.rdx ∧ (savedEvent s).regs.rsp = s.regs.rsp - 200 := by
  simp [reserved, savedInput, savedContext, savedEvent, afterPush, allocInstruction,
    inputInstruction, contextInstruction, eventInstruction, step, wellFormed2, Operand.isMem,
    Cpu.stopped, e.live, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.readOperand,
    Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask,
    pcAt, offsets, spillAddress, BitVec.sub_sub, BitVec.add_assoc, BitVec.and_allOnes, Flags.subResult]
  have mask : 18446744073709551615#64 = BitVec.allOnes 64 := rfl
  simp only [mask, BitVec.and_allOnes, BitVec.sub_sub, BitVec.reduceAdd, and_self]
  decide +kernel

theorem prepare {c flags} {g ep s} (e : Entry g ep s) :
    Replay c flags s.rip (continuation s) s.regs.rsp s
      (pushTrace s 6 ++ [.user (observe (afterPush s 6) allocInstruction),
        .user (observe (reserved s) inputInstruction),
        .user (observe (savedInput s) contextInstruction),
        .user (observe (savedContext s) eventInstruction)]) [] (savedEvent s) := by
  obtain ⟨liveA, liveC, liveD, _, pcA, pcC, pcD, _, memA, memC, memD, _, _, _, _, _⟩ := setup_facts e
  have stable (t : Cpu) (keep : t.mem = spills s 6) : Frame s t := by
    intro a outside
    rw [keep]
    exact spill_frame e 6 (by decide) a outside
  have alloc := ordinary_step (c := c) (flags := flags) (t := afterPush s 6) e ⟨6, by decide⟩ allocInstruction rfl e.live
    (spill_frame e 6 (by decide)) rfl (rfl : step allocInstruction (afterPush s 6) = reserved s)
  have ctx := ordinary_step (c := c) (flags := flags) e ⟨7, by decide⟩ inputInstruction rfl liveA
    (stable _ memA) pcA (rfl : step inputInstruction (reserved s) = savedInput s)
  have contextStep := ordinary_step (c := c) (flags := flags) e ⟨8, by decide⟩ contextInstruction rfl liveC
    (stable _ memC) pcC (rfl : step contextInstruction (savedInput s) = savedContext s)
  have output := ordinary_step (c := c) (flags := flags) e ⟨9, by decide⟩ eventInstruction rfl liveD
    (stable _ memD) pcD (rfl : step eventInstruction (savedContext s) = savedEvent s)
  exact (pushes e 6 (by decide)).append
    (alloc.append (ctx.append (contextStep.append output)))

theorem push_trace_within {g ep s} (e : Entry g ep s)
    (n : Nat) (fit : n ≤ 6) : TraceWithin s (pushTrace s n) := by
  induction n with
  | zero => intro obs h; cases h
  | succ n ih =>
    apply (ih (by omega)).append
    apply TraceWithin.single
    change FetchWithin s (afterPush s n).rip (pushInstruction n).len ∧
      AccessWithin s (observe (afterPush s n) (pushInstruction n))
    constructor
    · have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases which with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact parent_fetch_within (slot := ⟨0, by decide⟩) e rfl (by decide)
        | exact parent_fetch_within (slot := ⟨1, by decide⟩) e rfl (by decide)
        | exact parent_fetch_within (slot := ⟨2, by decide⟩) e rfl (by decide)
        | exact parent_fetch_within (slot := ⟨3, by decide⟩) e rfl (by decide)
        | exact parent_fetch_within (slot := ⟨4, by decide⟩) e rfl (by decide)
        | exact parent_fetch_within (slot := ⟨5, by decide⟩) e rfl (by decide)
    · apply AccessWithin.writeOnly rfl rfl
      intro i inside
      left
      change (frame s.regs.rsp).Contains (s.regs.rsp - BitVec.ofNat 64 (8*n) - 8 + BitVec.ofNat 64 i)
      rw [BitVec.sub_sub]
      change (frame s.regs.rsp).Contains (s.regs.rsp - (BitVec.ofNat 64 (8*n) + BitVec.ofNat 64 8) + BitVec.ofNat 64 i)
      rw [← BitVec.ofNat_add]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        stack_span e (width := 8*n+8) (off := 0) (i := i) (by omega) (by omega)

theorem prepare_within {g ep s} (e : Entry g ep s) :
    TraceWithin s (pushTrace s 6 ++ [.user (observe (afterPush s 6) allocInstruction),
      .user (observe (reserved s) inputInstruction),
      .user (observe (savedInput s) contextInstruction),
      .user (observe (savedContext s) eventInstruction)]) := by
  apply (push_trace_within e 6 (by decide)).append
  intro obs present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  obtain ⟨_, _, _, _, aPC, cPC, dPC, _, _, _, _, _, _, _, _, _⟩ := setup_facts e
  rcases present with rfl | rfl | rfl | rfl
  · exact ⟨parent_fetch_within (slot := ⟨6, by decide⟩) (length := 7) e rfl (by decide),
      AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (length := 3) e aPC (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (length := 3) e cPC (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (length := 3) e dPC (by decide), AccessWithin.noData rfl rfl⟩

end Discv5.ShellOpen.X86_64.MacOS
