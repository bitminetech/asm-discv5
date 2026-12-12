import Proofs.Discv5ShellCloseX86_64WindowsPrologue
import Proofs.Discv5ShellCloseX86_64MacOSRetire
import Proofs.Discv5ShellCloseX86_64LinuxSteps

namespace Discv5.ShellClose.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Context)
open Discv5.ShellClose.X86_64.Linux (zero_effect zeroStatus)
open Discv5.ShellClose.X86_64.MacOS (Writes popRegister popLength popInstruction popState pop_facts pop_register_effect)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less immediate_add pop_effect return_effect read_word_unchanged)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

def popTrace (u : Cpu) : Nat → List Observation
  | 0 => []
  | n + 1 => popTrace u n ++ [observe (popState u n) (popInstruction n)]

theorem pop_slot (n : Nat) (fit : n < 6) :
    (wrap (29+n) (by change _ < 36; omega)).instruction = popInstruction n ∧
    offsets[29+n]! + popLength n = offsets[29+(n+1)]! := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> rfl

theorem pop_properties (s u : Cpu) (startPC : u.rip = (wrap 29).pc s.rip)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n : Nat) (fit : n ≤ 6) :
    (popState u n).ms = none ∧ (popState u n).mem = u.mem ∧
      (popState u n).regs.rsp = spillAddress s (6-n) ∧
      (popState u n).rip = (wrap (29+n) (by change _ < 36; omega)).pc s.rip := by
  induction n with
  | zero => exact ⟨live, rfl, startSP, startPC⟩
  | succ n ih =>
    have old := ih (by omega)
    have prop := pop_facts (popState u n) n (by omega) old.1
    change (step (popInstruction n) (popState u n)).ms = none ∧
      (step (popInstruction n) (popState u n)).mem = u.mem ∧
      (step (popInstruction n) (popState u n)).regs.rsp = spillAddress s (6-(n+1)) ∧
      (step (popInstruction n) (popState u n)).rip = (wrap (29+(n+1)) (by change _ < 36; omega)).pc s.rip
    refine ⟨prop.1, prop.2.1.trans old.2.1, ?_, ?_⟩
    · rw [prop.2.2.1, old.2.2.1]
      rw [← show 6 - (n+1) + 1 = 6-n by omega, ← spill_one_less, BitVec.sub_add_cancel]
    · rw [prop.2.2.2, old.2.2.2]
      change s.rip + BitVec.ofNat 64 offsets[29+n]! + BitVec.ofNat 64 (popLength n) =
        s.rip + BitVec.ofNat 64 offsets[29+(n+1)]!
      have next := (pop_slot n (by omega)).2
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem pops_register (s u : Cpu) (startPC : u.rip = (wrap 29).pc s.rip)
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

theorem pops_rax (s u : Cpu) (startPC : u.rip = (wrap 29).pc s.rip)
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

theorem pop_replay {g : Grants} {targets : ImportTargets} {c : Context}
    {replies : Replies} {s u : Cpu} (entry : Entry g targets c s)
    (startPC : u.rip = (wrap 29).pc s.rip) (startSP : u.regs.rsp = spillAddress s 6)
    (live : u.ms = none) (stable : Writes (allowedWrites s) s.mem u.mem) (n : Nat) (fit : n ≤ 6) :
    CertifiedReplay s targets replies u (popTrace u n) [] (popState u n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have old := pop_properties s u startPC startSP live n (by omega)
    let site := wrap (29+n) (by change _ < 36; omega)
    have code : Writes (allowedWrites s) s.mem (popState u n).mem := by
      rw [old.2.1]
      exact stable
    have inst : site.instruction = popInstruction n := (pop_slot n (by omega)).1
    have effect : step site.instruction (popState u n) = popState u (n+1) := by rw [inst]; rfl
    have run := executeSite (replies := replies) entry code site old.2.2.2 old.1 effect
    rw [inst] at run
    exact (ih (by omega)).append run

theorem popsAmbient (s u : Cpu) (startPC : u.rip = (wrap 29).pc s.rip)
    (startSP : u.regs.rsp = spillAddress s 6) (live : u.ms = none) (n : Nat) (fit : n ≤ 6) :
    Ambient u (popState u n) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have props := pop_properties s u startPC startSP live n (by omega)
    apply (ih (by omega)).trans
    change Ambient (popState u n) (step (popInstruction n) (popState u n))
    change Ambient (popState u n) (step ⟨.pop .q (.reg (popRegister n)), popLength n⟩ (popState u n))
    rw [pop_effect _ _ _ props.1]
    exact ⟨rfl, rfl, rfl, rfl⟩

def undoAlign (u : Cpu) : Cpu :=
  {u with
    regs := {u.regs with rsp := u.regs.rsp + 40}
    flags := Flags.add .q u.regs.rsp 40 u.flags
    rip := u.rip + 4}

def finalReturn (s u : Cpu) : Cpu :=
  let popped := popState (undoAlign (zeroStatus u)) 6
  {popped with
    regs := {popped.regs with rsp := s.regs.rsp + 8}
    rip := continuation s}

def tailTrace (u : Cpu) : List Observation :=
  let v := undoAlign (zeroStatus u)
  [observe u (wrap 27).instruction, observe (zeroStatus u) (wrap 28).instruction] ++
  popTrace v 6 ++ [observe (popState v 6) (wrap 35).instruction]

theorem undo_effect (u : Cpu) (live : u.ms = none) :
    step (wrap 28).instruction u = undoAlign u := by
  change step ⟨.bin .add .q (.reg .rsp) (.imm 40),4⟩ u = _
  rw [immediate_add u .rsp 40 4 live]
  rfl

theorem zeroFacts (u : Cpu) :
    (zeroStatus u).ms = u.ms ∧ (zeroStatus u).mem = u.mem ∧
      (zeroStatus u).regs.rsp = u.regs.rsp ∧ (zeroStatus u).rip = u.rip + 2 ∧
      (zeroStatus u).regs.rax = 0 := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem executeTail {g : Grants} {targets : ImportTargets} {c : Context}
    {replies : Replies} {s u : Cpu}
    (entry : Entry g targets c s) (live : u.ms = none)
    (writes : Writes (allowedWrites s) s.mem u.mem)
    (pc : u.rip = (wrap 27).pc s.rip) (sp : u.regs.rsp = spillAddress s 11) :
    CertifiedReplay s targets replies u (tailTrace u) [] (finalReturn s u) := by
  let z := zeroStatus u
  let v := undoAlign z
  have zf := zeroFacts u
  have zl : z.ms = none := zf.1.trans live
  have zm : z.mem = u.mem := zf.2.1
  have zpc : z.rip = (wrap 28).pc s.rip := by
    rw [zf.2.2.2.1, pc]
    change s.rip + 93#64 + 2#64 = s.rip + 95#64
    rw [BitVec.add_assoc]
    rfl
  have vpc : v.rip = (wrap 29).pc s.rip := by
    change z.rip + 4#64 = s.rip + 99#64
    rw [zpc]
    change s.rip + 95#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have vsp : v.regs.rsp = spillAddress s 6 := by
    change z.regs.rsp + 40#64 = _
    rw [zf.2.2.1, sp]
    unfold spillAddress
    bv_omega
  have vm : v.mem = u.mem := zm
  have vs : Writes (allowedWrites s) s.mem v.mem := vm.symm ▸ writes
  have a := executeSite (replies := replies) entry writes (wrap 27) pc live (zero_effect u live)
  have b := executeSite (replies := replies) (u := z) entry (zm.symm ▸ writes) (wrap 28)
    zpc zl (undo_effect z zl)
  have d := pop_replay (replies := replies) entry vpc vsp zl vs 6 (by decide)
  let w := popState v 6
  have wf := pop_properties s v vpc vsp zl 6 (by decide)
  have wm : w.mem = u.mem := wf.2.1.trans vm
  have wsp : w.regs.rsp = s.regs.rsp := by
    have h := wf.2.2.1
    change w.regs.rsp = s.regs.rsp - 0#64 at h
    simpa only [BitVec.sub_zero] using h
  have ret : Discv5.Bucket.X86_64.continuation w = continuation s := by
    change w.mem.readSize .q w.regs.rsp = continuation s
    rw [wm, wsp]
    apply read_word_unchanged
    intro i fit
    exact keepByte entry writes (returnSlot s) (by simp) _
      (region_offset _ (entry.valid (returnSlot s) (by simp)) _ fit)
  have target : canonical (Discv5.Bucket.X86_64.continuation w) = true := by
    rw [ret]
    simpa only [BitVec.add_zero] using (entry.targetsExecutable.2.2 0 (by decide)).2
  have effect : step (wrap 35).instruction w = finalReturn s u := by
    change step ⟨.ret,1⟩ w = _
    rw [return_effect w wf.1 target, ret, wsp]
    rfl
  have final := executeSite (replies := replies) (u := w) entry (wm.symm ▸ writes) (wrap 35)
    wf.2.2.2 wf.1 effect
  change CertifiedReplay s targets replies u
    (([observe u (wrap 27).instruction, observe z (wrap 28).instruction] ++ popTrace v 6) ++ _) [] _
  rw [List.append_assoc]
  exact a.append (b.append (d.append final))

end Discv5.ShellClose.X86_64.Windows
