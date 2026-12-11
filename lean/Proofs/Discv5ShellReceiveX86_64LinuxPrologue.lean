import Proofs.Discv5ShellReceiveX86_64LinuxAccess

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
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

private theorem push_decode (n : Nat) (fit : n < 6) :
    instruction (⟨n, by change n < 89; omega⟩ : Slot) = .user (pushInstruction n) ∧
    offsets[n]! + (pushInstruction n).len = offsets[n+1]! := by
  have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> rfl

theorem push_step {g table socket deadline s} (e : Entry g table socket deadline s)
    (n : Nat) (fit : n < 6) :
    Replay s.rip (continuation s) s.regs.rsp (afterPush s n)
      [.user (observe (afterPush s n) (pushInstruction n))] [] (afterPush s (n + 1)) := by
  let i : Slot := ⟨n, by change n < 89; omega⟩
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

theorem pushes {g table socket deadline s} (e : Entry g table socket deadline s)
    (n : Nat) (fit : n ≤ 6) :
    Replay s.rip (continuation s) s.regs.rsp s (pushTrace s n) [] (afterPush s n) := by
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

def allocInstruction : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 168), 7⟩
def contextInstruction : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
def deadlineInstruction : Instr := ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
def eventInstruction : Instr := ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩
def callInstruction : Instr := ⟨.call (.rel (-703)), 5⟩

def allocated (s : Cpu) : Cpu := step allocInstruction (afterPush s 6)
def savedContext (s : Cpu) : Cpu := step contextInstruction (allocated s)
def savedDeadline (s : Cpu) : Cpu := step deadlineInstruction (savedContext s)
def savedEvent (s : Cpu) : Cpu := step eventInstruction (savedDeadline s)
def firstClock (s : Cpu) : Cpu := ((savedEvent s).push .q (s.rip + 31)).setRip (clockBase s.rip)

theorem setup_facts {g table socket deadline s} (e : Entry g table socket deadline s) :
    (allocated s).ms = none ∧ (savedContext s).ms = none ∧ (savedDeadline s).ms = none ∧
    (savedEvent s).ms = none ∧
    (allocated s).rip = pcAt s.rip ⟨7, by decide⟩ ∧ (savedContext s).rip = pcAt s.rip ⟨8, by decide⟩ ∧
    (savedDeadline s).rip = pcAt s.rip ⟨9, by decide⟩ ∧ (savedEvent s).rip = pcAt s.rip ⟨10, by decide⟩ ∧
    (allocated s).mem = spills s 6 ∧ (savedContext s).mem = spills s 6 ∧
    (savedDeadline s).mem = spills s 6 ∧ (savedEvent s).mem = spills s 6 ∧
    (savedEvent s).regs.rbx = s.regs.rdi ∧ (savedEvent s).regs.rbp = s.regs.rsi ∧
    (savedEvent s).regs.r12 = s.regs.rdx ∧ (savedEvent s).regs.rsp = s.regs.rsp - 216 := by
  simp [allocated, savedContext, savedDeadline, savedEvent, afterPush, allocInstruction,
    contextInstruction, deadlineInstruction, eventInstruction, step, wellFormed2, Operand.isMem,
    Cpu.stopped, e.live, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.getReg, Cpu.readOperand,
    Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask,
    pcAt, offsets, spillAddress, BitVec.sub_sub, BitVec.add_assoc, BitVec.and_allOnes, Flags.subResult]
  have mask : 18446744073709551615#64 = BitVec.allOnes 64 := rfl
  simp only [mask, BitVec.and_allOnes, BitVec.sub_sub, BitVec.reduceAdd, and_self]

theorem clock_call_target (base : Val) : base + 26 + 5 + (-703) = clockBase base := by
  unfold clockBase
  rw [BitVec.sub_eq_add_neg]
  bv_decide

theorem clock_target_canonical {g table socket deadline s}
    (e : Entry g table socket deadline s) : canonical (clockBase s.rip) = true := by
  have inside : (clockText s.rip).Contains (clockBase s.rip) := by
    simpa only [BitVec.add_zero] using
      Discv5.Bucket.X86_64.offset_in e.clockCodeValid (show 0 < (clockText s.rip).size from by change 0 < 61; decide)
  exact (e.codeGrant _ (.inr (.inl inside))).2

theorem firstClock_shape {g table socket deadline s}
    (e : Entry g table socket deadline s) :
    (firstClock s).rip = clockBase s.rip ∧
    (firstClock s).regs.rsp = s.regs.rsp - 224 ∧
    (firstClock s).mem = (spills s 6).writeSize .q (s.regs.rsp - 224) (s.rip + 31) ∧
    (firstClock s).ms = none := by
  obtain ⟨_, _, _, live, _, _, _, _, _, _, _, keep, _, _, _, sp⟩ := setup_facts e
  refine ⟨rfl, ?_, ?_, live⟩
  · change (savedEvent s).regs.rsp - 8#64 = _
    rw [sp, BitVec.sub_sub]
    rfl
  · change (savedEvent s).mem.writeSize .q ((savedEvent s).regs.rsp - 8#64) (s.rip + 31) = _
    rw [keep, sp, BitVec.sub_sub]
    rfl

theorem firstClock_frame {g table socket deadline s}
    (e : Entry g table socket deadline s) : Frame s (firstClock s) := by
  intro a outside
  rw [(firstClock_shape e).2.2.1]
  unfold Mem.writeSize
  rw [Discv5.Bucket.X86_64.writeN_outside, spill_frame e 6 (by decide) a outside]
  intro j fit same
  change j < 8 at fit
  have atFrame : (frame s.regs.rsp).Contains (s.regs.rsp - 224 + BitVec.ofNat 64 j) := by
    simpa only [BitVec.add_zero] using
      stack_span e (width := 224) (off := 0) (i := j) (by decide) (by omega)
  exact outside (.inl (same ▸ atFrame))

theorem firstClock_stepped {g table socket deadline s}
    (e : Entry g table socket deadline s) :
    Replay s.rip (continuation s) s.regs.rsp (savedEvent s)
      [.user (observe (savedEvent s) callInstruction)] [] (firstClock s) := by
  obtain ⟨_, _, _, live, _, _, _, pc, _, _, _, keep, _, _, _, _⟩ := setup_facts e
  have canon : canonical ((savedEvent s).rip + 5 + (-703)) = true := by
    rw [pc]
    change canonical (s.rip + 26 + 5 + (-703)) = true
    rw [clock_call_target]
    exact clock_target_canonical e
  apply ordinary_step e ⟨10, by decide⟩ _ rfl live
  · intro a away
    rw [keep]
    exact spill_frame e 6 (by decide) a away
  · exact pc
  · change step callInstruction (savedEvent s) = firstClock s
    unfold callInstruction
    rw [call_effect _ _ live canon, pc]
    change ((savedEvent s).push .q (s.rip + 26 + 5)).setRip (s.rip + 26 + 5 + (-703)) = _
    rw [clock_call_target]
    simp only [firstClock, BitVec.add_assoc, BitVec.reduceAdd]
    rfl

theorem prepare {g table socket deadline s} (e : Entry g table socket deadline s) :
    Replay s.rip (continuation s) s.regs.rsp s
      (pushTrace s 6 ++ [.user (observe (afterPush s 6) allocInstruction),
        .user (observe (allocated s) contextInstruction),
        .user (observe (savedContext s) deadlineInstruction),
        .user (observe (savedDeadline s) eventInstruction),
        .user (observe (savedEvent s) callInstruction)]) [] (firstClock s) := by
  obtain ⟨liveA, liveC, liveD, _, pcA, pcC, pcD, _, memA, memC, memD, _, _, _, _, _⟩ := setup_facts e
  have stable (t : Cpu) (keep : t.mem = spills s 6) : Frame s t := by
    intro a outside
    rw [keep]
    exact spill_frame e 6 (by decide) a outside
  have alloc := ordinary_step (t := afterPush s 6) e ⟨6, by decide⟩ allocInstruction rfl e.live
    (spill_frame e 6 (by decide)) rfl (rfl : step allocInstruction (afterPush s 6) = allocated s)
  have ctx := ordinary_step e ⟨7, by decide⟩ contextInstruction rfl liveA
    (stable _ memA) pcA (rfl : step contextInstruction (allocated s) = savedContext s)
  have deadlineStep := ordinary_step e ⟨8, by decide⟩ deadlineInstruction rfl liveC
    (stable _ memC) pcC (rfl : step deadlineInstruction (savedContext s) = savedDeadline s)
  have output := ordinary_step e ⟨9, by decide⟩ eventInstruction rfl liveD
    (stable _ memD) pcD (rfl : step eventInstruction (savedDeadline s) = savedEvent s)
  exact (pushes e 6 (by decide)).append
    (alloc.append (ctx.append (deadlineStep.append (output.append (firstClock_stepped e)))))

theorem push_trace_within {g table socket deadline s} (e : Entry g table socket deadline s)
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

theorem prepare_within {g table socket deadline s} (e : Entry g table socket deadline s) :
    TraceWithin s (pushTrace s 6 ++ [.user (observe (afterPush s 6) allocInstruction),
      .user (observe (allocated s) contextInstruction),
      .user (observe (savedContext s) deadlineInstruction),
      .user (observe (savedDeadline s) eventInstruction),
      .user (observe (savedEvent s) callInstruction)]) := by
  apply (push_trace_within e 6 (by decide)).append
  intro obs present
  simp only [List.mem_cons, List.not_mem_nil, or_false] at present
  obtain ⟨_, _, _, _, aPC, cPC, dPC, ePC, _, _, _, _, _, _, _, rsp⟩ := setup_facts e
  rcases present with rfl | rfl | rfl | rfl | rfl
  · exact ⟨parent_fetch_within (slot := ⟨6, by decide⟩) (length := 7) e rfl (by decide),
      AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (length := 3) e aPC (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (length := 3) e cPC (by decide), AccessWithin.noData rfl rfl⟩
  · exact ⟨parent_fetch_within (length := 3) e dPC (by decide), AccessWithin.noData rfl rfl⟩
  · refine ⟨parent_fetch_within (length := 5) e ePC (by decide), AccessWithin.writeOnly rfl rfl ?_⟩
    intro i fit
    left
    rw [rsp]
    change (frame s.regs.rsp).Contains (s.regs.rsp - 216 - 8 + BitVec.ofNat 64 i)
    rw [BitVec.sub_sub]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      stack_span e (width := 224) (off := 0) (i := i) (by decide) (by omega)

end Discv5.ShellReceive.X86_64.Linux
