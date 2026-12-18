import Proofs.Discv5ShellOpenX86_64MacOSLocal
import Proofs.Discv5ShellOpenX86_64MacOSAccess
import Proofs.Discv5ShellOpenX86_64MacOSFetch

namespace Discv5.ShellOpen.X86_64.MacOS

open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch popState popLength popInstruction popRegister pop_facts pop_register_effect)

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less pop_effect immediate_add return_effect read_word_unchanged)

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def popTrace (u : Cpu) : Nat → List Observation
  | 0 => []
  | n + 1 => popTrace u n ++ [.user ⟨(popState u n).rip, popLength n, some ((popState u n).regs.rsp, 8), none⟩]

theorem return_word {g ep s u} (entry : Entry g ep s)
    (stable : Frame s u) : u.mem.readSize .q s.regs.rsp = continuation s := by
  apply read_word_unchanged
  intro i fit
  apply stable
  apply entry.inputApart (returnSlot s.regs.rsp) (by simp)
  exact Discv5.Bucket.X86_64.offset_in (entry.regionsValid _ (by simp)) fit

omit host in
theorem pop_slot (n : Nat) (fit : n < 6) :
    instruction (⟨78+n, by change 78+n < 85; omega⟩ : Slot) = (popInstruction n) ∧
    offsets[(⟨78+n, by change 78+n < 85; omega⟩ : Slot).val]! + popLength n = offsets[(⟨78+(n+1), by change 78+(n+1) < 85; omega⟩ : Slot).val]! := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> rfl

omit host in
theorem pop_properties (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨78, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n : Nat) (fit : n ≤ 6) :
    (popState u n).ms = none ∧ (popState u n).mem = u.mem ∧
      (popState u n).regs.rsp = spillAddress s (6-n) ∧
      (popState u n).rip = pcAt s.rip ⟨78+n, by change 78+n < 85; omega⟩ := by
  induction n with
  | zero => exact ⟨live, rfl, startSP, startPC⟩
  | succ n ih =>
    have old := ih (by omega)
    have prop := pop_facts (popState u n) n (by omega) old.1
    change (step (popInstruction n) (popState u n)).ms = none ∧
      (step (popInstruction n) (popState u n)).mem = u.mem ∧
      (step (popInstruction n) (popState u n)).regs.rsp = spillAddress s (6-(n+1)) ∧
      (step (popInstruction n) (popState u n)).rip = pcAt s.rip ⟨78+(n+1), by change 78+(n+1) < 85; omega⟩
    refine ⟨prop.1, prop.2.1.trans old.2.1, ?_, ?_⟩
    · rw [prop.2.2.1, old.2.2.1]
      rw [← show 6 - (n+1) + 1 = 6-n by omega, ← spill_one_less, BitVec.sub_add_cancel]
    · rw [prop.2.2.2, old.2.2.2]
      unfold pcAt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have next := (pop_slot n (by omega)).2
      rw [next]

theorem pop_replay {env flags} {g ep s u} (entry : Entry g ep s)
    (startPC : u.rip = pcAt s.rip ⟨78, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (stable : Frame s u)
    (n : Nat) (fit : n ≤ 6) :
    Replay env flags s.rip (continuation s) s.regs.rsp u (popTrace u n) [] (popState u n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have old := pop_properties s u startPC startSP live n (by omega)
    let i : Slot := ⟨78+n, by change 78+n < 85; omega⟩
    have frame : Frame s (popState u n) := by
      intro a outside
      rw [old.2.1]
      exact stable a outside
    have run := ordinary_step (c := env) (flags := flags) entry i (popInstruction n) (pop_slot n (by omega)).1 old.1 frame old.2.2.2 rfl
    have obs : observe (popState u n) (popInstruction n) =
        ⟨(popState u n).rip, popLength n, some ((popState u n).regs.rsp, 8), none⟩ := by
      have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [obs] at run
    exact (ih (by omega)).append run

omit host in
theorem pops_register (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨78, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n k : Nat) (nf : n ≤ 6) (kf : k < 6) :
    (popState u n).regs.get (spillRegister k) =
      if 6-k ≤ n then u.mem.readSize .q (spillAddress s (k+1)) else u.regs.get (spillRegister k) := by
  induction n with
  | zero => simp [popState, show ¬6-k ≤ 0 by omega]
  | succ n ih =>
    have props := pop_properties s u startPC startSP live n (by omega)
    change (step (popInstruction n) (popState u n)).regs.get (spillRegister k) = _
    rw [pop_register_effect _ n k (by omega) kf props.1]
    by_cases current : k = 5-n
    · rw [if_pos current, props.2.1, props.2.2.1]
      have idx : 6-n = k+1 := by omega
      have eligible : 6-k ≤ n+1 := by omega
      rw [if_pos eligible, idx]
    · simp only [current, if_false]
      rw [ih (by omega)]
      have matchCond : (6-k ≤ n) ↔ (6-k ≤ n+1) := by omega
      simp [matchCond]

omit host in
theorem pops_rax (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨78, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n : Nat) (fit : n ≤ 6) :
    (popState u n).regs.rax = u.regs.rax := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := pop_properties s u startPC startSP live n (by omega)
    change (step (popInstruction n) (popState u n)).regs.rax = _
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [popInstruction, popRegister, popLength, spillRegister, pop_effect, old.1,
        Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, ih (by omega)]

def returnedState (s u : Cpu) : Cpu :=
  ((popState u 6).setReg .q .rsp (s.regs.rsp + 8#64)).setRip (continuation s)

omit host in
theorem returnedState_saved (s u : Cpu) (startPC : u.rip = pcAt s.rip ⟨78, by decide⟩)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none)
    (saved : ∀ k < 6, u.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k))
    (k : Nat) (fit : k < 6) :
    (returnedState s u).regs.get (spillRegister k) = s.regs.get (spillRegister k) := by
  have value := pops_register s u startPC startSP live 6 k (by decide) fit
  have loaded : (popState u 6).regs.get (spillRegister k) = s.regs.get (spillRegister k) := by
    simpa [show 6-k ≤ 6 by omega, saved k fit] using value
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [returnedState, spillRegister, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.writeView] using loaded

theorem return_replay {env flags} {g ep s u}
    (entry : Entry g ep s)
    (startPC : u.rip = pcAt s.rip ⟨78, by decide⟩) (startSP : u.regs.rsp = spillAddress s 6)
    (live : u.ms = none) (stable : Frame s u) :
    Replay env flags s.rip (continuation s) s.regs.rsp (popState u 6)
      [.user (observe (popState u 6) ⟨.ret, 1⟩)] [] (returnedState s u) := by
  have props := pop_properties s u startPC startSP live 6 (by decide)
  have ptr : (popState u 6).regs.rsp = s.regs.rsp := by
    simpa [spillAddress] using props.2.2.1
  have ret : Discv5.Bucket.X86_64.continuation (popState u 6) = continuation s := by
    change (popState u 6).mem.readSize .q (popState u 6).regs.rsp = _
    rw [props.2.1, ptr, return_word entry stable]
  have canon : canonical (Discv5.Bucket.X86_64.continuation (popState u 6)) = true := by
    rw [ret]
    exact entry.resume.1
  have execution : step ⟨.ret, 1⟩ (popState u 6) = returnedState s u := by
    rw [return_effect _ props.1 canon, ptr, ret]
    rfl
  have frame : Frame s (popState u 6) := by
    intro a outside
    rw [props.2.1]
    exact stable a outside
  exact ordinary_step entry ⟨84, by decide⟩ _ rfl props.1 frame props.2.2.2 execution

def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def releaseFrame : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩

def epilogueState (u : Cpu) : Cpu := step releaseFrame (step clearStatus u)

omit host in
theorem epilogue_setup (s u : Cpu) (pc : u.rip = pcAt s.rip ⟨76, by decide⟩)
    (sp : u.regs.rsp = s.regs.rsp - 200) (live : u.ms = none) :
    (step clearStatus u).rip = pcAt s.rip ⟨77, by decide⟩ ∧
      (step clearStatus u).mem = u.mem ∧ (step clearStatus u).ms = none ∧
      (epilogueState u).rip = pcAt s.rip ⟨78, by decide⟩ ∧
      (epilogueState u).regs.rsp = spillAddress s 6 ∧
      (epilogueState u).mem = u.mem ∧ (epilogueState u).ms = none ∧
      (epilogueState u).regs.rax = 0 := by
  let t := step clearStatus u
  have cleared : t.rip = pcAt s.rip ⟨77, by decide⟩ ∧ t.mem = u.mem ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp - 200 ∧ t.regs.rax = 0 := by
    simp [t, clearStatus, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get,
      Regs.set, Value.writeView, Value.trunc, pc, sp, pcAt, offsets, BitVec.add_assoc]
    decide +kernel
  obtain ⟨tp, tm, tl, ts, tz⟩ := cleared
  refine ⟨tp, tm, tl, ?_⟩
  change (step releaseFrame t).rip = _ ∧ (step releaseFrame t).regs.rsp = _ ∧
    (step releaseFrame t).mem = _ ∧ (step releaseFrame t).ms = _ ∧ (step releaseFrame t).regs.rax = _
  rw [show releaseFrame = ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩ from rfl,
    immediate_add t .rsp 152 7 tl]
  simp [Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set, Value.writeView, tp,
    tm, tl, ts, tz, pcAt, offsets, spillAddress, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  decide +kernel

theorem epilogue_replay {env flags} {g ep s u} (e : Entry g ep s)
    (pc : u.rip = pcAt s.rip ⟨76, by decide⟩) (sp : u.regs.rsp = s.regs.rsp - 200)
    (live : u.ms = none) (stable : Frame s u) :
    Replay env flags s.rip (continuation s) s.regs.rsp u
      ([.user (observe u clearStatus), .user (observe (step clearStatus u) releaseFrame)] ++
        popTrace (epilogueState u) 6 ++
        [.user (observe (popState (epilogueState u) 6) ⟨.ret, 1⟩)]) [] (returnedState s (epilogueState u)) := by
  obtain ⟨clearPC, clearMem, clearLive, popPC, popSP, popMem, popLive, _⟩ :=
    epilogue_setup s u pc sp live
  have clearFrame : Frame s (step clearStatus u) := by
    intro a outside
    rw [clearMem]
    exact stable a outside
  have popFrame : Frame s (epilogueState u) := by
    intro a outside
    rw [popMem]
    exact stable a outside
  have a := ordinary_step (c := env) (flags := flags) e ⟨76, by decide⟩ clearStatus rfl live stable pc rfl
  have b := ordinary_step (c := env) (flags := flags) e ⟨77, by decide⟩ releaseFrame rfl clearLive clearFrame clearPC
    (rfl : step releaseFrame (step clearStatus u) = epilogueState u)
  have c := pop_replay (env := env) (flags := flags) e popPC popSP popLive popFrame 6 (by decide)
  have d := return_replay (env := env) (flags := flags) e popPC popSP popLive popFrame
  exact ((a.append b).append c).append d

theorem pop_trace_within {g ep s u} (e : Entry g ep s)
    (pc : u.rip = pcAt s.rip ⟨78, by decide⟩) (sp : u.regs.rsp = spillAddress s 6)
    (live : u.ms = none) (n : Nat) (fit : n ≤ 6) : TraceWithin s (popTrace u n) := by
  induction n with
  | zero => intro obs listed; cases listed
  | succ n ih =>
    apply (ih (by omega)).append
    apply TraceWithin.single
    obtain ⟨_, _, readSP, site⟩ := pop_properties s u pc sp live n (by omega)
    constructor
    · have choices : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl
      · exact parent_fetch_within (slot := ⟨78, by decide⟩) (length := 2) e site (by decide)
      · exact parent_fetch_within (slot := ⟨79, by decide⟩) (length := 2) e site (by decide)
      · exact parent_fetch_within (slot := ⟨80, by decide⟩) (length := 2) e site (by decide)
      · exact parent_fetch_within (slot := ⟨81, by decide⟩) (length := 2) e site (by decide)
      · exact parent_fetch_within (slot := ⟨82, by decide⟩) (length := 1) e site (by decide)
      · exact parent_fetch_within (slot := ⟨83, by decide⟩) (length := 1) e site (by decide)
    · apply AccessWithin.readOnly rfl rfl
      intro i byte
      left
      change (frame s.regs.rsp).Contains ((popState u n).regs.rsp + BitVec.ofNat 64 i)
      rw [readSP]
      simpa only [spillAddress, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        stack_span e (width := 8*(6-n)) (off := 0) (i := i) (by omega) (by omega)

theorem epilogue_within {g ep s u} (e : Entry g ep s)
    (pc : u.rip = pcAt s.rip ⟨76, by decide⟩) (sp : u.regs.rsp = s.regs.rsp - 200)
    (live : u.ms = none) :
    TraceWithin s ([.user (observe u clearStatus), .user (observe (step clearStatus u) releaseFrame)] ++
      popTrace (epilogueState u) 6 ++ [.user (observe (popState (epilogueState u) 6) ⟨.ret, 1⟩)]) := by
  obtain ⟨clearPC, _, _, popPC, popSP, _, popLive, _⟩ := epilogue_setup s u pc sp live
  have head : TraceWithin s [.user (observe u clearStatus), .user (observe (step clearStatus u) releaseFrame)] := by
    intro obs listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl
    · exact ⟨parent_fetch_within (length := 2) e pc (by decide), AccessWithin.noData rfl rfl⟩
    · exact ⟨parent_fetch_within (length := 7) e clearPC (by decide), AccessWithin.noData rfl rfl⟩
  refine (head.append (pop_trace_within e popPC popSP popLive 6 (by decide))).append (.single ?_)
  obtain ⟨_, _, finalSP, finalPC⟩ := pop_properties s _ popPC popSP popLive 6 (by decide)
  refine ⟨parent_fetch_within (slot := ⟨84, by decide⟩) (length := 1) e finalPC (by decide),
    AccessWithin.readOnly rfl rfl ?_⟩
  intro i fit
  right
  left
  change (returnSlot s.regs.rsp).Contains ((popState (epilogueState u) 6).regs.rsp + BitVec.ofNat 64 i)
  rw [finalSP]
  simpa [spillAddress] using Discv5.Bucket.X86_64.offset_in (e.regionsValid (returnSlot s.regs.rsp) (by simp)) fit

omit host in
theorem epilogue_result {s u : Cpu}
    (pc : u.rip = pcAt s.rip ⟨76, by decide⟩) (sp : u.regs.rsp = s.regs.rsp - 200)
    (live : u.ms = none)
    (saved : ∀ k < 6, u.mem.readSize .q (spillAddress s (k+1)) = s.regs.get (spillRegister k)) :
    let v := returnedState s (epilogueState u)
    v.rip = continuation s ∧ v.regs.rsp = s.regs.rsp + 8 ∧ v.regs.rax = 0 ∧
      v.mem = u.mem ∧ v.ms = none ∧ ∀ k < 6, v.regs.get (spillRegister k) = s.regs.get (spillRegister k) := by
  obtain ⟨_, _, _, popPC, popSP, popMem, popLive, zero⟩ := epilogue_setup s u pc sp live
  obtain ⟨lastLive, lastMem, _, _⟩ := pop_properties s (epilogueState u) popPC popSP popLive 6 (by decide)
  refine ⟨rfl, rfl, ?_, lastMem.trans popMem, lastLive, ?_⟩
  · exact (pops_rax s (epilogueState u) popPC popSP popLive 6 (by decide)).trans zero
  · apply returnedState_saved s (epilogueState u) popPC popSP popLive
    rw [popMem]
    exact saved

omit host in
theorem epilogue_direction {s u : Cpu}
    (pc : u.rip = pcAt s.rip ⟨76, by decide⟩) (sp : u.regs.rsp = s.regs.rsp - 200)
    (live : u.ms = none) :
    (returnedState s (epilogueState u)).flags.df = u.flags.df := by
  let t := step clearStatus u
  obtain ⟨_, _, tl, popPC, popSP, _, popLive, _⟩ := epilogue_setup s u pc sp live
  have tdf : t.flags.df = u.flags.df := by
    simp [t, clearStatus, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Flags.logic,
      Flags.fromResult]
  have init : (epilogueState u).flags.df = u.flags.df := by
    change (step releaseFrame t).flags.df = _
    rw [show releaseFrame = ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩ from rfl,
      immediate_add t .rsp 152 7 tl]
    simpa [Cpu.setReg, Cpu.setFlags, Cpu.setRip, Flags.add, Flags.fromResult] using tdf
  have preserved (n : Nat) (fit : n ≤ 6) :
      (popState (epilogueState u) n).flags.df = u.flags.df := by
    induction n with
    | zero => exact init
    | succ n ih =>
      have old := pop_properties s (epilogueState u) popPC popSP popLive n (by omega)
      change (step (popInstruction n) (popState (epilogueState u) n)).flags.df = _
      have values : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases values with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simpa [popInstruction, popRegister, popLength, spillRegister, pop_effect, old.1,
          Cpu.setReg, Cpu.setRip] using (ih (by omega))
  exact preserved 6 (by decide)

omit host in
theorem epilogue_observable {s u : Cpu}
    (pc : u.rip = pcAt s.rip ⟨76, by decide⟩) (sp : u.regs.rsp = s.regs.rsp - 200)
    (live : u.ms = none) :
    let v := returnedState s (epilogueState u)
    v.rip = continuation s ∧ v.regs.rsp = s.regs.rsp + 8 ∧ v.regs.rax = 0 ∧
      v.mem = u.mem ∧ v.ms = none := by
  obtain ⟨_, _, _, popPC, popSP, popMem, popLive, zero⟩ := epilogue_setup s u pc sp live
  obtain ⟨lastLive, lastMem, _, _⟩ := pop_properties s (epilogueState u) popPC popSP popLive 6 (by decide)
  refine ⟨rfl, rfl, ?_, lastMem.trans popMem, lastLive⟩
  exact (pops_rax s (epilogueState u) popPC popSP popLive 6 (by decide)).trans zero

end Discv5.ShellOpen.X86_64.MacOS
