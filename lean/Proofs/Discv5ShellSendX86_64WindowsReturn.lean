import Proofs.Discv5ShellSendX86_64WindowsPrepare
import Proofs.Discv5ShellSendX86_64LinuxReturn

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spillRegister immediate_add)
open Discv5.ShellSend.X86_64.Linux (popInstruction popState pop_properties pcAt zeroStatus)

set_option maxRecDepth 5000

private theorem pop_offset (n : Nat) (fit : n ≤ 6) (base : Val) :
    pcAt (base + 6#64) ⟨39 + n, by change 39 + n < 46; omega⟩ =
      (Site.wrapper ⟨38 + n, by change 38 + n < 45; omega⟩).address base := by
  have offsets : ∀ i : Fin 7, linuxOffsets[39 + i.val]! + 6 = windowsOffsets[38 + i.val]! := by decide +kernel
  change base + 6#64 + BitVec.ofNat 64 linuxOffsets[39+n]! =
    base + BitVec.ofNat 64 windowsOffsets[38+n]!
  rw [← offsets ⟨n, by omega⟩, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (6#64)]

theorem pop_walk {api g table socket act initial u} (entry : ScopedEntry api g table socket act initial)
    (phase : Phase) (pc : u.rip = initial.rip + 155) (sp : u.regs.rsp = spillAddress initial 6)
    (live : u.ms = none) (stable : Frame api initial u) (n : Nat) (fit : n ≤ 6) :
    ∃ trace, Replay api g table socket initial.rip (continuation initial) phase u trace []
      phase (popState u n) ∧ trace.length = n ∧ trace = popTrace initial n := by
  let anchor := initial.setRip (initial.rip + 6#64)
  have anchored : u.rip = pcAt anchor.rip ⟨39, by decide⟩ := by
    rw [pc]
    exact (pop_offset 0 (by decide) initial.rip).symm
  induction n with
  | zero => exact ⟨[], .empty _ _, rfl, rfl⟩
  | succ n ih =>
    have small : n < 6 := by omega
    have props := pop_properties anchor u anchored sp live n (by omega)
    have frame : Frame api initial (popState u n) := by
      intro a outside
      rw [props.2.1]
      exact stable a outside
    let i : WrapperSite := ⟨38 + n, by change 38 + n < 45; omega⟩
    have atSite : (popState u n).rip = (Site.wrapper i).address initial.rip :=
      props.2.2.2.trans (pop_offset n (by omega) initial.rip)
    have execute : step (Site.wrapper i).instruction (popState u n) = popState u (n+1) := by
      change step (siteInstr i) (popState u n) = _
      rw [wrapper_pop_decoded ⟨n, small⟩]
      rfl
    obtain ⟨_, earlier, length, prior⟩ := ih (by omega)
    refine ⟨_, earlier.append (.extend (entry.userStep frame (.wrapper i) atSite props.1 execute phase)
      (.empty _ _)), by simp [length], ?_⟩
    rw [prior, popTrace]
    change popTrace initial n ++ [Observation.ordinary (observe (popState u n) (siteInstr i))] = _
    rw [wrapper_pop_decoded ⟨n, small⟩]
    change _ ++ [Observation.ordinary ⟨(popState u n).rip, Linux.popLength n, some ((popState u n).regs.rsp, 8), none⟩] = _
    have currentSP : (popState u n).regs.rsp = spillAddress initial (6 - n) := props.2.2.1
    rw [currentSP, atSite]
    rfl

structure Returned (api : APIs) (initial final : Cpu) : Prop where
  live : final.ms = none
  frame : Frame api initial final
  result : final.regs.rax = 0
  pc : final.rip = continuation initial
  stack : final.regs.rsp = initial.regs.rsp + 8
  restored : ∀ i < 6, final.regs.get (spillRegister i) = initial.regs.get (spillRegister i)

theorem release_locals (s v : Cpu) (live : v.ms = none)
    (stack : v.regs.rsp = s.regs.rsp - 232) :
    let u := step (siteInstr ⟨37, by decide⟩) v
    u.regs.rsp = Discv5.Bucket.X86_64.spillAddress s 6 ∧ u.rip = v.rip + 7 ∧ u.mem = v.mem := by
  have opcode : siteInstr ⟨37, by decide⟩ = ⟨.bin .add .q (.reg .rsp) (.imm 184), 7⟩ := rfl
  dsimp only
  rw [opcode, immediate_add v _ _ _ live]
  simp [Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set, Regs.get, Value.writeView_q, stack,
    Discv5.Bucket.X86_64.spillAddress, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem tail_replay {api g table socket act initial v} (entry : ScopedEntry api g table socket act initial)
    (phase : Phase) (live : v.ms = none) (stable : Frame api initial v)
    (sp : v.regs.rsp = initial.regs.rsp - 232) (pc : v.rip = initial.rip + 146)
    (saved : ∀ i < 6, v.mem.readSize .q (spillAddress initial (i + 1)) =
      initial.regs.get (spillRegister i)) :
    ∃ trace t, Replay api g table socket initial.rip (continuation initial) phase v trace []
      phase t ∧ trace.length = 9 ∧ t.mem = v.mem ∧ Returned api initial t ∧ trace = returnTailTrace initial := by
  let zero := zeroStatus v
  let u := step (siteInstr ⟨37, by decide⟩) zero
  have xor : step (siteInstr ⟨36, by decide⟩) v = zero := by
    change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ v = _
    rw [step_xor_reg_reg .d .rax .rax live]
    simp [zero, zeroStatus, Regs.set, Value.writeView, Value.trunc, Size.mask]
  have zeroPC : zero.rip = (Site.wrapper ⟨37, by decide⟩).address initial.rip := by
    change v.rip + 2#64 = initial.rip + 148#64
    rw [pc, BitVec.add_assoc]
    rfl
  have fixed := release_locals initial zero live sp
  have uPC : u.rip = initial.rip + 155 := by
    rw [fixed.2.1, zeroPC]
    change initial.rip + 148#64 + 7#64 = initial.rip + 155#64
    rw [BitVec.add_assoc]
    rfl
  have uLive : u.ms = none := by
    change (step ⟨.bin .add .q (.reg .rsp) (.imm 184), 7⟩ zero).ms = none
    rw [immediate_add zero _ _ _ live]
    exact live
  have uRax : u.regs.rax = 0 := by
    change (step ⟨.bin .add .q (.reg .rsp) (.imm 184), 7⟩ zero).regs.rax = 0
    rw [immediate_add zero _ _ _ live]
    rfl
  have uMem : u.mem = v.mem := fixed.2.2
  have uFrame : Frame api initial u := by
    intro a outside
    rw [uMem]
    exact stable a outside
  have x := entry.userStep stable (.wrapper ⟨36, by decide⟩) pc live xor phase
  have free := entry.userStep (t := zero) stable (.wrapper ⟨37, by decide⟩) zeroPC live rfl phase
  obtain ⟨trace, pops, count, popped⟩ := pop_walk entry phase uPC fixed.1 uLive uFrame 6 (by decide)
  have restored := pop_and_return initial u uPC uLive fixed.1 (fun i fit => by
    rw [uMem]
    exact saved i fit) (return_word entry uFrame) (entry.outsideReturns (continuation initial) (by simp)).1
  let p := popState u 6
  have pLive : p.ms = none := by
    exact (pop_properties (initial.setRip (initial.rip + 6#64)) u
      (uPC.trans (pop_offset 0 (by decide) initial.rip).symm) fixed.1 uLive 6 (by decide)).1
  have pFrame : Frame api initial p := by
    have m := (pop_properties (initial.setRip (initial.rip + 6#64)) u
      (uPC.trans (pop_offset 0 (by decide) initial.rip).symm) fixed.1 uLive 6 (by decide)).2.1
    intro a outside
    rw [show p.mem = u.mem from m]
    exact uFrame a outside
  have ret := entry.userStep pFrame (.wrapper ⟨44, by decide⟩) restored.1 pLive rfl phase
  refine ⟨_, _, .extend x (.extend free (pops.append (.extend ret (.empty _ _)))), ?_,
    restored.2.2.2.2.2.1.trans uMem, ?_, ?_⟩
  · simp [count]
  · refine ⟨restored.2.1, ?_, restored.2.2.2.2.1.trans uRax, restored.2.2.2.1,
      restored.2.2.1, restored.2.2.2.2.2.2⟩
    intro a outside
    change (step (siteInstr ⟨44, by decide⟩) (popState u 6)).mem.read a = _
    rw [restored.2.2.2.2.2.1]
    exact uFrame a outside
  · have pSP := (pop_properties (initial.setRip (initial.rip + 6#64)) u
      (uPC.trans (pop_offset 0 (by decide) initial.rip).symm) fixed.1 uLive 6 (by decide)).2.2.1
    change [Observation.ordinary ⟨v.rip, 2, none, none⟩, Observation.ordinary ⟨zero.rip, 7, none, none⟩] ++
      (trace ++ [Observation.ordinary ⟨p.rip, 1, some (p.regs.rsp, 8), none⟩]) = _
    rw [pc, zeroPC, popped, restored.1, show p.regs.rsp = initial.regs.rsp from by
      change (popState u 6).regs.rsp = initial.regs.rsp
      exact pSP.trans (by change initial.regs.rsp - 0#64 = initial.regs.rsp; simp)]
    simp only [returnTailTrace, List.append_assoc]
    rfl

end Discv5.ShellSend.X86_64.Windows
