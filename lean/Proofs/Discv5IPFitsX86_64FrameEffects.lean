import Proofs.Discv5IPFitsX86_64Frame
namespace Discv5.IPFits.X86_64
open X86
set_option maxRecDepth 6500
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000 in
theorem store_mem (s : Cpu) (ea : Ea) (r : GPR) (n : Nat) (a : Val) (live : s.ms = none)
 (outside : ∀ j, j < 8 → a ≠ ea.addr s (s.rip + BitVec.ofNat 64 n) + BitVec.ofNat 64 j) :
 (step ⟨.mov .q (.mem ea) (.reg r), n⟩ s).mem.read a = s.mem.read a := by
 simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
 Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
 Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
 Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or]
 split <;> try rfl
 all_goals simp only [Cpu.writeMem, Mem.writeSize]
 all_goals try {apply Discv5.Bucket.X86_64.writeN_outside; exact outside}
set_option maxHeartbeats 400000 in
theorem storeimm_mem (s : Cpu) (ea : Ea) (r : Val) (n : Nat) (a : Val) (live : s.ms = none)
 (outside : ∀ j, j < 8 → a ≠ ea.addr s (s.rip + BitVec.ofNat 64 n) + BitVec.ofNat 64 j) :
 (step ⟨.mov .q (.mem ea) (.imm r), n⟩ s).mem.read a = s.mem.read a := by
 simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
 Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
 Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
 Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or]
 split <;> try rfl
 all_goals simp only [Cpu.writeMem, Mem.writeSize]
 all_goals try {apply Discv5.Bucket.X86_64.writeN_outside; exact outside}

set_option maxHeartbeats 400000 in
theorem inc_mem (s : Cpu) (ea : Ea) (n : Nat) (a : Val) (live : s.ms = none)
 (outside : ∀ j, j < 8 → a ≠ ea.addr s (s.rip + BitVec.ofNat 64 n) + BitVec.ofNat 64 j) :
 (step ⟨.un .inc .q (.mem ea), n⟩ s).mem.read a = s.mem.read a := by
 simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
 Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
 Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
 Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or]
 split <;> try rfl
 all_goals simp only [Cpu.writeMem, Mem.writeSize]
 all_goals try {apply Discv5.Bucket.X86_64.writeN_outside; exact outside}
theorem push_mem (s : Cpu) (r : GPR) (n : Nat) (a : Val) (live : s.ms = none)
 (outside : ∀ j, j < 8 → a ≠ (s.regs.rsp - 8#64) + BitVec.ofNat 64 j) :
 (step ⟨.push .q (.reg r), n⟩ s).mem.read a = s.mem.read a := by
 rw [Discv5.Bucket.X86_64.push_effect s r n live]
 simp only [Cpu.setRip, Cpu.push, Cpu.setReg, Cpu.writeMem, Mem.writeSize]
 apply Discv5.Bucket.X86_64.writeN_outside
 exact outside

theorem call_mem (s : Cpu) (v : Val) (a : Val) (live : s.ms = none)
 (outside : ∀ j, j < 8 → a ≠ (s.regs.rsp - 8#64) + BitVec.ofNat 64 j) :
 (step ⟨.call (.rel v), 5⟩ s).mem.read a = s.mem.read a := by
 by_cases h : canonical (s.rip + 5#64 + v) = true
 · rw [Discv5.Bucket.X86_64.call_effect s v live h]
   simp only [Cpu.setRip, Cpu.push, Cpu.setReg, Cpu.writeMem, Mem.writeSize]
   exact Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ outside
 · have effect : step ⟨.call (.rel v), 5⟩ s = s.halt (.unimplemented "non-canonical branch target (#GP(0) in hardware)") := by
     change (if s.stopped then s else if canonical (s.rip + 5#64 + v) then _ else _) = _
     simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, h]
   rw [effect]
   simp [Cpu.halt, live]
set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem Kind.memEffect {op : Instr} (k : Kind op) (s : Cpu) (a : Val) (live : s.ms = none)
    (outside : ∀ p n, (observe s op).write = some (p,n) → ∀ j, j < n → a ≠ p + BitVec.ofNat 64 j) :
    (step op s).mem.read a = s.mem.read a := by
  cases k with
  | ro h => rw [h.memEffect]
  | push r n => exact push_mem s r n a live (outside _ _ rfl)
  | call v => exact call_mem s v a live (outside _ _ rfl)
  | store ea r n => exact store_mem s ea r n a live (outside _ _ rfl)
  | storeImm ea v n => exact storeimm_mem s ea v n a live (outside _ _ rfl)
  | inc ea n => exact inc_mem s ea n a live (outside _ _ rfl)
  | pop | incReg | dec | cmpByte | cmpMR | cmpRM | orRM | shiftCL | setcc =>
    simp only [step, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
      Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or]
    repeat' first | rfl | split
theorem Replay.granted_effect {g : Grants} {initial s t : Cpu} {events : List Access}
    (entry : Entry g initial) (replay : Replay initial.rip (returnPC initial) s events t)
    (stable : stableBytes initial s) (grants : ∀ e ∈ events, Granted g initial e) :
    stableBytes initial t ∧ ambient t = ambient s := by
  induction replay with
  | done => exact ⟨stable, rfl⟩
  | @next current target op tail live away fetched rest ih =>
    obtain ⟨caller, lan, prefixLoaded⟩ := stable_images entry stable
    have linked := fetch_member caller lan prefixLoaded fetched
    have kind := linked_kind linked
    have granted : Granted g initial (observe current op) := grants _ (by simp)
    have preserved (a : Val) (outside : ¬(stack initial).Contains a) :
        (step op current).mem.read a = current.mem.read a := by
      apply kind.memEffect current a live
      intro p n observed j hj equal
      have inside := (granted.2.2 p n observed).1 j hj
      exact outside (equal ▸ inside)
    have nextStable : stableBytes initial (step op current) := by
      intro a outside
      exact (preserved a outside).trans (stable a outside)
    obtain ⟨lastStable, lastAmbient⟩ := ih nextStable (fun e he => grants e (by simp [he]))
    exact ⟨lastStable, lastAmbient.trans (kind.ambientEffect current)⟩

theorem completed_prefix_effect {g : Grants} {initial final : Cpu} {trace : List Access}
    (entry : Entry g initial) (run : Completed initial final trace) {mid : Cpu} {events : List Access}
    (partialRun : Replay initial.rip (returnPC initial) initial events mid) :
    stableBytes initial mid ∧ ambient mid = ambient initial := by
  obtain ⟨tail, full, _⟩ := Replay.prefix run.1 run.2 partialRun
  have allowed := completed_grants entry run
  apply partialRun.granted_effect entry (by intro a _; rfl)
  intro e seen
  apply allowed
  rw [full]
  exact List.mem_append_left _ seen
theorem completed_core_frame {g : Grants} {initial final : Cpu} {trace : List Access}
    (entry : Entry g initial) (run : Completed initial final trace) : CoreFrame initial final :=
  (completed_prefix_effect entry run run.1).2

theorem completed_effects {g : Grants} {initial final : Cpu} {trace : List Access}
    (entry : Entry g initial) (run : Completed initial final trace) :
    ∀ n (within : n < trace.length), ∃ current next op,
      Retirement initial final trace n within current next op ∧ LinkedInstruction op := by
  apply effects_from_stable_prefix entry run
  intro mid events replay
  exact (completed_prefix_effect entry run replay).1
end Discv5.IPFits.X86_64
