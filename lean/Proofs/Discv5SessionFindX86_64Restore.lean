import Proofs.Discv5SessionFindX86_64Scan

namespace Discv5.SessionFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less spillRegister pop_effect return_effect)

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def restoreTrace (s : Cpu) : List Access :=
  [event s.rip 33, readEvent s.rip 34 (spillAddress s 6) 8,
    readEvent s.rip 35 (spillAddress s 5) 8, readEvent s.rip 36 (spillAddress s 4) 8,
    readEvent s.rip 37 (spillAddress s 3) 8, readEvent s.rip 38 (spillAddress s 2) 8,
    readEvent s.rip 39 (spillAddress s 1) 8, readEvent s.rip 40 s.regs.rsp 8]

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
    (c33 : Cursor initial 33 s) (sp : s.regs.rsp = spillAddress initial 7) :
    ∃ t, Replay initial.rip (continuation initial) s (restoreTrace initial) t ∧
      t.rip = continuation initial ∧ t.regs.rsp = initial.regs.rsp + 8#64 ∧
      t.regs.rax = s.regs.rax ∧ saved initial t ∧ ambient t = ambient initial ∧ Frame initial t.mem := by
  obtain ⟨h33, c34⟩ := c33.arithmeticAt (j := 34) entry .add (Or.inl rfl) .rsp 8 4 rfl rfl
  have aligned : (arithmetic s .add .rsp 8 (sitePC initial.rip 34)).regs.rsp = spillAddress initial 6 := by
    change s.regs.rsp + 8#64 = _
    rw [sp, stack_up]
  obtain ⟨h34, c35⟩ := c34.popAt (j := 35) entry 5 (by decide) aligned 2 rfl rfl
  obtain ⟨h35, c36⟩ := c35.popAt (j := 36) entry 4 (by decide) rfl 2 rfl rfl
  obtain ⟨h36, c37⟩ := c36.popAt (j := 37) entry 3 (by decide) rfl 2 rfl rfl
  obtain ⟨h37, c38⟩ := c37.popAt (j := 38) entry 2 (by decide) rfl 2 rfl rfl
  obtain ⟨h38, c39⟩ := c38.popAt (j := 39) entry 1 (by decide) rfl 1 rfl rfl
  obtain ⟨h39, c40⟩ := c39.popAt (j := 40) entry 0 (by decide) rfl 1 rfl rfl
  have initialSP : spillAddress initial 0 = initial.regs.rsp := by
    unfold spillAddress
    exact BitVec.sub_zero _
  refine finish entry h33 h34 h35 h36 h37 h38 h39 c40 (by
    change spillAddress initial 0 = initial.regs.rsp
    exact initialSP) ?_ ?_
  · rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
where
  finish {b : Authority} {origin s s34 s35 s36 s37 s38 s39 s40 : Cpu}
      (permit : Entry b origin)
      (h33 : Replay origin.rip (continuation origin) s [event origin.rip 33] s34)
      (h34 : Replay origin.rip (continuation origin) s34 [readEvent origin.rip 34 (spillAddress origin 6) 8] s35)
      (h35 : Replay origin.rip (continuation origin) s35 [readEvent origin.rip 35 (spillAddress origin 5) 8] s36)
      (h36 : Replay origin.rip (continuation origin) s36 [readEvent origin.rip 36 (spillAddress origin 4) 8] s37)
      (h37 : Replay origin.rip (continuation origin) s37 [readEvent origin.rip 37 (spillAddress origin 3) 8] s38)
      (h38 : Replay origin.rip (continuation origin) s38 [readEvent origin.rip 38 (spillAddress origin 2) 8] s39)
      (h39 : Replay origin.rip (continuation origin) s39 [readEvent origin.rip 39 (spillAddress origin 1) 8] s40)
      (c40 : Cursor origin 40 s40) (sp : s40.regs.rsp = origin.regs.rsp)
      (result : s40.regs.rax = s.regs.rax) (kept : saved origin s40) :
      ∃ t, Replay origin.rip (continuation origin) s (restoreTrace origin) t ∧
        t.rip = continuation origin ∧ t.regs.rsp = origin.regs.rsp + 8#64 ∧
        t.regs.rax = s.regs.rax ∧ saved origin t ∧ ambient t = ambient origin ∧ Frame origin t.mem := by
    have link : Discv5.Bucket.X86_64.continuation s40 = continuation origin := by
      change s40.mem.readSize .q s40.regs.rsp = _
      rw [sp]
      exact c40.frame.outside.continuation permit
    let t := (s40.setReg .q .rsp (origin.regs.rsp + 8#64)).setRip (continuation origin)
    have effect : step (instructionAt 40) s40 = t := by
      change step ⟨.ret, 1⟩ s40 = _
      rw [return_effect _ c40.live (by rw [link]; exact permit.returnCanonical), link, sp]
    have trace : observe s40 (instructionAt 40) = readEvent origin.rip 40 origin.regs.rsp 8 := by
      change (⟨s40.rip, 1, some (s40.regs.rsp, 8), none⟩ : Access) = _
      rw [sp, c40.pc]
      rfl
    have h40 := c40.instruction permit effect trace
    have run := h33.append (h34.append (h35.append (h36.append (h37.append (h38.append (h39.append h40))))))
    exact ⟨t, run, rfl, rfl, result, kept, c40.stable, c40.frame.outside⟩

end Discv5.SessionFind.X86_64
