import Proofs.Discv5RequestMatchX86_64Data
import Proofs.Discv5RequestMatchX86_64Loans


namespace Discv5.RequestMatch.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less spillRegister pop_effect return_effect)

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def restoreTrace (s : Cpu) : List Access :=
  [event s.rip 39, readEvent s.rip 40 (spillAddress s 6) 8,
    readEvent s.rip 41 (spillAddress s 5) 8, readEvent s.rip 42 (spillAddress s 4) 8,
    readEvent s.rip 43 (spillAddress s 3) 8, readEvent s.rip 44 (spillAddress s 2) 8,
    readEvent s.rip 45 (spillAddress s 1) 8, readEvent s.rip 46 s.regs.rsp 8]

def saved (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
  t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15

private theorem stack_up (s : Cpu) (n : Nat) :
    spillAddress s (n + 1) + 8#64 = spillAddress s n := by
  rw [← spill_one_less s n, BitVec.sub_add_cancel]

def restoreRegister (initial s : Cpu) (j : Site) (n : Nat) : Cpu :=
  {s with
    regs := ({s.regs with rsp := spillAddress initial n}).set (spillRegister n)
      (initial.regs.get (spillRegister n))
    rip := sitePC initial.rip j}

theorem Cursor.popAt {a : Authority} {initial s : Cpu} {i j : Site}
    (entry : Entry a initial) (c : Cursor initial i s) (n : Nat) (within : n < 6)
    (sp : s.regs.rsp = spillAddress initial (n + 1)) (len : Nat)
    (op : instructionAt i = ⟨.pop .q (.reg (spillRegister n)), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s [readEvent initial.rip i (spillAddress initial (n + 1)) 8]
      (restoreRegister initial s j n) ∧ Cursor initial j (restoreRegister initial s j n) := by
  have effect : step (instructionAt i) s = restoreRegister initial s j n := by
    rw [op, pop_effect _ _ _ c.live, sp, c.frame.saved n within, stack_up, c.pc, site_add _ i j _ next]
    simp [restoreRegister, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView_q]
  have trace : observe s (instructionAt i) = readEvent initial.rip i (spillAddress initial (n + 1)) 8 := by
    unfold readEvent
    rw [op]
    simp only [observe, c.pc, sp]
  exact c.scalar (j := j) entry effect rfl rfl rfl trace

theorem restore {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (c26 : Cursor initial 39 s) (sp : s.regs.rsp = spillAddress initial 7) :
    ∃ t, Replay initial.rip (continuation initial) s (restoreTrace initial) t ∧
      t.rip = continuation initial ∧ t.regs.rsp = initial.regs.rsp + 8#64 ∧
      t.regs.rax = s.regs.rax ∧ saved initial t ∧ ambient t = ambient initial ∧ Frame initial t.mem := by
  obtain ⟨h26, c27⟩ := c26.arithmeticAt (j := 40) entry .add (Or.inl rfl) .rsp 8 4 rfl rfl
  have aligned : (arithmetic s .add .rsp 8 (sitePC initial.rip 40)).regs.rsp = spillAddress initial 6 := by
    change s.regs.rsp + 8#64 = _
    rw [sp, stack_up]
  obtain ⟨h27, c28⟩ := c27.popAt (j := 41) entry 5 (by decide) aligned 2 rfl rfl
  obtain ⟨h28, c29⟩ := c28.popAt (j := 42) entry 4 (by decide) rfl 2 rfl rfl
  obtain ⟨h29, c30⟩ := c29.popAt (j := 43) entry 3 (by decide) rfl 2 rfl rfl
  obtain ⟨h30, c31⟩ := c30.popAt (j := 44) entry 2 (by decide) rfl 2 rfl rfl
  obtain ⟨h31, c32⟩ := c31.popAt (j := 45) entry 1 (by decide) rfl 1 rfl rfl
  obtain ⟨h32, c33⟩ := c32.popAt (j := 46) entry 0 (by decide) rfl 1 rfl rfl
  have initialSP : spillAddress initial 0 = initial.regs.rsp := by
    unfold spillAddress
    exact BitVec.sub_zero _
  refine finish entry h26 h27 h28 h29 h30 h31 h32 c33 (by
    change spillAddress initial 0 = initial.regs.rsp
    exact initialSP) ?_ ?_
  · rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
where
  finish {b : Authority} {origin s s27 s28 s29 s30 s31 s32 s33 : Cpu}
      (permit : Entry b origin)
      (h26 : Replay origin.rip (continuation origin) s [event origin.rip 39] s27)
      (h27 : Replay origin.rip (continuation origin) s27 [readEvent origin.rip 40 (spillAddress origin 6) 8] s28)
      (h28 : Replay origin.rip (continuation origin) s28 [readEvent origin.rip 41 (spillAddress origin 5) 8] s29)
      (h29 : Replay origin.rip (continuation origin) s29 [readEvent origin.rip 42 (spillAddress origin 4) 8] s30)
      (h30 : Replay origin.rip (continuation origin) s30 [readEvent origin.rip 43 (spillAddress origin 3) 8] s31)
      (h31 : Replay origin.rip (continuation origin) s31 [readEvent origin.rip 44 (spillAddress origin 2) 8] s32)
      (h32 : Replay origin.rip (continuation origin) s32 [readEvent origin.rip 45 (spillAddress origin 1) 8] s33)
      (c33 : Cursor origin 46 s33) (sp : s33.regs.rsp = origin.regs.rsp)
      (result : s33.regs.rax = s.regs.rax) (kept : saved origin s33) :
      ∃ t, Replay origin.rip (continuation origin) s (restoreTrace origin) t ∧
        t.rip = continuation origin ∧ t.regs.rsp = origin.regs.rsp + 8#64 ∧
        t.regs.rax = s.regs.rax ∧ saved origin t ∧ ambient t = ambient origin ∧ Frame origin t.mem := by
    have link : Discv5.Bucket.X86_64.continuation s33 = continuation origin := by
      change s33.mem.readSize .q s33.regs.rsp = _
      rw [sp]
      exact c33.frame.outside.continuation permit
    let t := (s33.setReg .q .rsp (origin.regs.rsp + 8#64)).setRip (continuation origin)
    have effect : step (instructionAt 46) s33 = t := by
      change step ⟨.ret, 1⟩ s33 = _
      rw [return_effect _ c33.live (by rw [link]; exact permit.returnCanonical), link, sp]
    have trace : observe s33 (instructionAt 46) = readEvent origin.rip 46 origin.regs.rsp 8 := by
      change (⟨s33.rip, 1, some (s33.regs.rsp, 8), none⟩ : Access) = _
      rw [sp, c33.pc]
      rfl
    have h33 := c33.instruction permit effect trace
    have run := h26.append (h27.append (h28.append (h29.append (h30.append (h31.append (h32.append h33))))))
    exact ⟨t, run, rfl, rfl, result, kept, c33.stable, c33.frame.outside⟩

end Discv5.RequestMatch.X86_64
