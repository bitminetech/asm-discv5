import Proofs.Discv5ChallengeFindX86_64Prepare

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less spillRegister pop_effect return_effect)

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def restoreTrace (s : Cpu) : List Access :=
  [event s.rip 61, readEvent s.rip 62 (spillAddress s 6) 8,
    readEvent s.rip 63 (spillAddress s 5) 8, readEvent s.rip 64 (spillAddress s 4) 8,
    readEvent s.rip 65 (spillAddress s 3) 8, readEvent s.rip 66 (spillAddress s 2) 8,
    readEvent s.rip 67 (spillAddress s 1) 8, readEvent s.rip 68 s.regs.rsp 8]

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
    (c61 : Cursor initial 61 s) (sp : s.regs.rsp = spillAddress initial 9) :
    ∃ t, Replay initial.rip (continuation initial) s (restoreTrace initial) t ∧
      t.rip = continuation initial ∧ t.regs.rsp = initial.regs.rsp + 8#64 ∧
      t.regs.rax = s.regs.rax ∧ saved initial t ∧ ambient t = ambient initial ∧ Frame initial t.mem ∧ t.mem = s.mem := by
  obtain ⟨h61, c62⟩ := c61.arithmeticAt (j := 62) entry .add (Or.inl rfl) .rsp 24 4 rfl rfl
  have aligned : (arithmetic s .add .rsp 24 (sitePC initial.rip 62)).regs.rsp = spillAddress initial 6 := by
    change s.regs.rsp + 24#64 = _
    rw [sp]
    change initial.regs.rsp - 72#64 + 24#64 = initial.regs.rsp - 48#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show (-72#64) + 24#64 = -48#64 by decide]
    exact (BitVec.sub_eq_add_neg _ _).symm
  obtain ⟨h62, c63⟩ := c62.popAt (j := 63) entry 5 (by decide) aligned 2 rfl rfl
  obtain ⟨h63, c64⟩ := c63.popAt (j := 64) entry 4 (by decide) rfl 2 rfl rfl
  obtain ⟨h64, c65⟩ := c64.popAt (j := 65) entry 3 (by decide) rfl 2 rfl rfl
  obtain ⟨h65, c66⟩ := c65.popAt (j := 66) entry 2 (by decide) rfl 2 rfl rfl
  obtain ⟨h66, c67⟩ := c66.popAt (j := 67) entry 1 (by decide) rfl 1 rfl rfl
  obtain ⟨h67, c68⟩ := c67.popAt (j := 68) entry 0 (by decide) rfl 1 rfl rfl
  have initialSP : spillAddress initial 0 = initial.regs.rsp := by
    unfold spillAddress
    exact BitVec.sub_zero _
  refine finish entry h61 h62 h63 h64 h65 h66 h67 c68 (by
    change spillAddress initial 0 = initial.regs.rsp
    exact initialSP) ?_ ?_ ?_
  · simp [restoreRegister, Regs.set, spillRegister, arithmetic]
  · simp [saved, restoreRegister, Regs.set, Regs.get, spillRegister]
  · simp [restoreRegister, arithmetic]
where
  finish {b : Authority} {origin s s62 s63 s64 s65 s66 s67 s68 : Cpu}
      (permit : Entry b origin)
      (h61 : Replay origin.rip (continuation origin) s [event origin.rip 61] s62)
      (h62 : Replay origin.rip (continuation origin) s62 [readEvent origin.rip 62 (spillAddress origin 6) 8] s63)
      (h63 : Replay origin.rip (continuation origin) s63 [readEvent origin.rip 63 (spillAddress origin 5) 8] s64)
      (h64 : Replay origin.rip (continuation origin) s64 [readEvent origin.rip 64 (spillAddress origin 4) 8] s65)
      (h65 : Replay origin.rip (continuation origin) s65 [readEvent origin.rip 65 (spillAddress origin 3) 8] s66)
      (h66 : Replay origin.rip (continuation origin) s66 [readEvent origin.rip 66 (spillAddress origin 2) 8] s67)
      (h67 : Replay origin.rip (continuation origin) s67 [readEvent origin.rip 67 (spillAddress origin 1) 8] s68)
      (c68 : Cursor origin 68 s68) (sp : s68.regs.rsp = origin.regs.rsp)
      (result : s68.regs.rax = s.regs.rax) (kept : saved origin s68) (mem : s68.mem = s.mem) :
      ∃ t, Replay origin.rip (continuation origin) s (restoreTrace origin) t ∧
        t.rip = continuation origin ∧ t.regs.rsp = origin.regs.rsp + 8#64 ∧
        t.regs.rax = s.regs.rax ∧ saved origin t ∧ ambient t = ambient origin ∧ Frame origin t.mem ∧ t.mem = s.mem := by
    have link : Discv5.Bucket.X86_64.continuation s68 = continuation origin := by
      change s68.mem.readSize .q s68.regs.rsp = _
      rw [sp]
      exact c68.frame.outside.continuation permit
    let t := (s68.setReg .q .rsp (origin.regs.rsp + 8#64)).setRip (continuation origin)
    have effect : step (instructionAt 68) s68 = t := by
      change step ⟨.ret, 1⟩ s68 = _
      rw [return_effect _ c68.live (by rw [link]; exact permit.returnCanonical), link, sp]
    have trace : observe s68 (instructionAt 68) = readEvent origin.rip 68 origin.regs.rsp 8 := by
      change (⟨s68.rip, 1, some (s68.regs.rsp, 8), none⟩ : Access) = _
      rw [sp, c68.pc]
      rfl
    have h68 := c68.instruction permit effect trace
    have run := h61.append (h62.append (h63.append (h64.append (h65.append (h66.append (h67.append h68))))))
    exact ⟨t, run, rfl, rfl, result, kept, c68.stable, c68.frame.outside, mem⟩

end Discv5.ChallengeFind.X86_64
