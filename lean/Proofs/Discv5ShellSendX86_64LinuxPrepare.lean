import Proofs.Discv5ShellSendX86_64LinuxPrologue
import Models.Discv5ShellSendX86_64LinuxTrace

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (spillAddress spills immediate_sub)
open Discv5.ShellSockaddr.X86_64 (shift_span)

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def atOffset (s : Cpu) (n : Nat) : Cpu :=
  s.setRip (s.rip + BitVec.ofNat 64 n)

def allocate (s : Cpu) : Cpu :=
  let u := afterPush s 6
  {u with
    regs := {u.regs with rsp := sockaddrAddress s}
    flags := Flags.sub .q u.regs.rsp 136 u.flags
    rip := s.rip + 17}

def moveArgs (s : Cpu) (n : Nat) : Cpu :=
  let u := allocate s
  {u with
    regs := {u.regs with
      rbx := if n > 0 then s.regs.rdi else u.regs.rbx
      rbp := if n > 1 then s.regs.rsi else u.regs.rbp
      r12 := if n > 2 then s.regs.rdx else u.regs.r12}
    rip := s.rip + BitVec.ofNat 64 (17 + 3*n)}

def eventWord (n : Nat) : Val :=
  match n with
  | 0 => 24
  | 1 => 7
  | _ => 0

def eventMemory (s : Cpu) : Nat → Mem
  | 0 => spills s 6
  | n + 1 => (eventMemory s n).writeSize .q (s.regs.rdx + BitVec.ofNat 64 (8*n)) (eventWord n)

def afterEvent (s : Cpu) (n : Nat) : Cpu :=
  let u := moveArgs s 3
  {u with
    mem := eventMemory s n
    rip := s.rip + BitVec.ofNat 64 linuxOffsets[10 + n]!}

def afterErrorDefault (s : Cpu) : Cpu :=
  let u := afterEvent s 3
  {u with regs := {u.regs with r13 := 22}, rip := s.rip + 58}

def actionKind (s : Cpu) : Val := s.mem.readSize .q (s.regs.rsi + 8)

def afterKindTest (s : Cpu) : Cpu :=
  let u := afterErrorDefault s
  {u with flags := Flags.sub .q (actionKind s) 1 u.flags, rip := s.rip + 63}

def startingBranch (s : Cpu) : Cpu :=
  (afterKindTest s).setRip (s.rip + (if actionKind s = 1#64 then 65 else 135))

theorem allocate_frame {g : Grants} {table socket action s}
    (e : Entry g table socket action s) : Frame s (allocate s) :=
  push_frame e 6 (by decide)

theorem allocate_step {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (c : SendCompletion) : ∃ trace, Replay c s.rip (continuation s) (afterPush s 6) trace [] (allocate s) ∧
      trace.length = 1 ∧ trace = [ordinaryAt s 10 7] := by
  have live : (afterPush s 6).ms = none := e.live
  have eq : step ⟨.bin .sub .q (.reg .rsp) (.imm 136), 7⟩ (afterPush s 6) = allocate s := by
    rw [immediate_sub _ _ _ _ live]
    simp [allocate, afterPush, Regs.get, Cpu.setRip, Cpu.setFlags, Cpu.setReg, Regs.set,
      spillAddress, sockaddrAddress, Value.writeView, Value.trunc, BitVec.sub_sub, BitVec.add_assoc, linuxOffsets]
  exact ⟨_, userStep e c ⟨6, by decide⟩ _ rfl live (push_frame e 6 (by decide)) rfl eq, rfl, rfl⟩

theorem moveArgs_step {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (c : SendCompletion) (n : Nat) (fit : n < 3) :
    ∃ trace, Replay c s.rip (continuation s) (moveArgs s n) trace [] (moveArgs s (n+1)) ∧ trace.length = 1 ∧ trace = moveTrace s n := by
  have stable (k : Nat) : Frame s (moveArgs s k) := allocate_frame e
  have live (k : Nat) : (moveArgs s k).ms = none := e.live
  have which : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases which with rfl | rfl | rfl
  · have eq : step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ (moveArgs s 0) = moveArgs s 1 := by
      rw [step_mov_reg_reg .q .rbx .rdi (live 0)]
      simp [moveArgs, allocate, afterPush, Regs.set, Regs.get, Cpu.getReg, Value.writeView,
        Value.trunc_q, BitVec.add_assoc]
    exact ⟨_, userStep e c ⟨7, by decide⟩ _ rfl (live 0) (stable 0) rfl eq, rfl, rfl⟩
  · have eq : step ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ (moveArgs s 1) = moveArgs s 2 := by
      rw [step_mov_reg_reg .q .rbp .rsi (live 1)]
      simp [moveArgs, allocate, afterPush, Regs.set, Regs.get, Cpu.getReg, Value.writeView,
        Value.trunc_q, BitVec.add_assoc]
    exact ⟨_, userStep e c ⟨8, by decide⟩ _ rfl (live 1) (stable 1) rfl eq, rfl, rfl⟩
  · have eq : step ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ (moveArgs s 2) = moveArgs s 3 := by
      rw [step_mov_reg_reg .q .r12 .rdx (live 2)]
      simp [moveArgs, allocate, afterPush, Regs.set, Regs.get, Cpu.getReg, Value.writeView,
        Value.trunc_q, BitVec.add_assoc]
    exact ⟨_, userStep e c ⟨9, by decide⟩ _ rfl (live 2) (stable 2) rfl eq, rfl, rfl⟩

theorem afterEvent_frame {g : Grants} {table socket action s}
    (e : Entry g table socket action s) (n : Nat) (fit : n ≤ 3) :
    Frame s (afterEvent s n) := by
  induction n with
  | zero => exact allocate_frame e
  | succ n ih =>
    have fitOff : 8*n + 8 ≤ 24 := by omega
    have region : (eventRegion s).Valid := e.regionsValid _ (by simp)
    exact write_word_frame (ih (by omega)) (fun i hi => .inr (shift_span region fitOff i hi))

private theorem event_mov (s : Cpu) (n : Nat) (fit : n < 3) (live : (afterEvent s n).ms = none) :
    step ⟨.mov .q (.mem {base := some .r12, disp := BitVec.ofNat 64 (8*n)})
      (.imm (eventWord n)), if n = 0 then 8 else 9⟩ (afterEvent s n) = afterEvent s (n+1) := by
  have running : s.ms = none := live
  have which : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases which with rfl | rfl | rfl <;>
    simp [step, Cpu.stopped, running, allocate, afterPush, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked,
      Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, wellFormed2, Operand.isMem,
      Ea.addr, Ea.offset, afterEvent, moveArgs, eventMemory, eventWord, Regs.get, BitVec.add_assoc, linuxOffsets]

theorem afterEvent_step {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (c : SendCompletion) (n : Nat) (fit : n < 3) :
    ∃ trace, Replay c s.rip (continuation s) (afterEvent s n) trace [] (afterEvent s (n+1)) ∧ trace.length = 1 ∧ trace = eventTrace s n := by
  let site : Site := ⟨10+n, by change 10+n < 46; omega⟩
  let insn : Instr := ⟨.mov .q (.mem {base := some .r12, disp := BitVec.ofNat 64 (8*n)})
      (.imm (eventWord n)), if n = 0 then 8 else 9⟩
  have native : archiveInstruction site = .user insn := by
    have which : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases which with rfl | rfl | rfl <;> rfl
  have live : (afterEvent s n).ms = none := e.live
  have observed : observe (afterEvent s n) insn =
      ⟨(afterEvent s n).rip, if n = 0 then 8 else 9, none,
        some (s.regs.rdx + BitVec.ofNat 64 (8*n), 8)⟩ := by
    simp [observe, insn, Ea.addr, Ea.offset, afterEvent, moveArgs, Regs.get]
  refine ⟨_, userStep e c site insn native live (afterEvent_frame e n (by omega)) rfl
    (event_mov s n fit live), rfl, ?_⟩
  rw [observed]
  rfl

theorem kind_step {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (c : SendCompletion) : ∃ trace, Replay c s.rip (continuation s)
      (afterEvent s 3) trace [] (startingBranch s) ∧ trace.length = 3 ∧ trace = dispatchTrace s := by
  have live0 : (afterEvent s 3).ms = none := e.live
  have live1 : (afterErrorDefault s).ms = none := e.live
  have live2 : (afterKindTest s).ms = none := e.live
  have stable := afterEvent_frame e 3 (by decide)
  have default : step ⟨.mov .d (.reg .r13) (.imm 22), 6⟩ (afterEvent s 3) = afterErrorDefault s := by
    rw [step_mov_reg_imm .d .r13 22 live0]
    simp [afterErrorDefault, afterEvent, Regs.set, Regs.get, Value.writeView, Value.trunc,
      BitVec.add_assoc, linuxOffsets, Size.mask]
  let ea : Ea := {base := some .rbp, disp := 8}
  have cmp : step ⟨.bin .cmp .q (.mem ea) (.imm 1), 5⟩ (afterErrorDefault s) = afterKindTest s := by
    have span : 8 + 8 ≤ (actionRegion s action).size := by cases action <;> simp [actionRegion] <;> omega
    have word := action_word e (t := afterErrorDefault s) stable 8 span
    rw [step_cmp_mem_imm .q ea 1 live1 rfl]
    have rbp : (afterErrorDefault s).regs.get .rbp = s.regs.rsi := rfl
    have address : ea.addr (afterErrorDefault s) ((afterErrorDefault s).rip + 5#64) =
        s.regs.rsi + 8#64 := by
      simp [ea, Ea.addr, Ea.offset, rbp]
    rw [address, word, Value.trunc_q]
    simp [afterKindTest, afterErrorDefault, actionKind, BitVec.add_assoc]
  have canonical : canonical ((afterKindTest s).rip + 2 + 70) = true := by
    change canonical (s.rip + 63 + 2 + 70) = true
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact canonical_site e ⟨36, by decide⟩
  have condition : Cc.ne.eval (afterKindTest s).flags = decide (actionKind s ≠ 1#64) := by
    simp only [afterKindTest, Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc_q]
    by_cases h : actionKind s = 1#64
    · simp [h]
    · simp [h, BitVec.sub_eq_iff_eq_add, beq_iff_eq]
  have branch : step ⟨.jcc .ne 70, 2⟩ (afterKindTest s) = startingBranch s := by
    rw [step_jcc .ne 70 live2 (fun _ => canonical), condition]
    by_cases h : actionKind s = 1#64 <;> simp [h, startingBranch, afterKindTest, Cpu.setRip, BitVec.add_assoc]
  have x := userStep e c ⟨13, by decide⟩ _ rfl live0 stable rfl default
  have y := userStep e c ⟨14, by decide⟩ ⟨.bin .cmp .q (.mem ea) (.imm 1), 5⟩ rfl live1 stable rfl cmp
  have z := userStep e c ⟨15, by decide⟩ _ rfl live2 stable rfl branch
  refine ⟨_, x.append (y.append z), rfl, ?_⟩
  have rbp : (afterErrorDefault s).regs.get .rbp = s.regs.rsi := rfl
  simp [observe, dispatchTrace, ordinaryAt, afterErrorDefault, afterKindTest, afterEvent,
    Ea.addr, Ea.offset, ea, rbp, moveArgs, Regs.get, linuxOffsets]

end Discv5.ShellSend.X86_64.Linux
