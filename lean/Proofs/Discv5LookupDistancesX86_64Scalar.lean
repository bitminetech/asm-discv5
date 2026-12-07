import Proofs.Discv5LookupDistancesX86_64

namespace Discv5.LookupDistances.X86_64

open X86 Discv5.Baseline

def liveRegisters : Nat → List GPR
  | 19 => [.rax]
  | 22 => [.rax, .rbx]
  | 25 => [.rbx, .rbp]
  | 31 => [.rbx, .rbp, .r12]
  | 47 | 53 | 55 | 65 | 80 | 83 | 85 | 95 => [.rbx, .rbp, .r12, .r13, .rax]
  | 58 | 62 | 88 | 92 => [.rbx, .rbp, .r12, .r13, .rax, .rcx]
  | 106 => [.rbp, .r12]
  | 109 => [.rax, .r12]
  | 112 => [.rax, .rdx]
  | _ => [.rbx, .rbp, .r12, .r13]

def readsFlags (pc : Nat) : Prop := pc = 41 ∨ pc = 53 ∨ pc = 75 ∨ pc = 83

/-- These are the flags read by the four conditional branches. The byte offsets
between them do not expose the undefined flags written by SHL or OR. -/
def branchFlags (flags : Flags) : Bool × Bool × Bool × Bool :=
  (flags.cf, flags.zf, flags.sf, flags.of)

def ScalarMatch (base : Address) (real relative : Cpu) : Prop :=
  real.rip = base + relative.rip ∧
    (liveRegisters relative.rip.toNat).map real.regs.get =
      (liveRegisters relative.rip.toNat).map relative.regs.get ∧
    (readsFlags relative.rip.toNat → branchFlags real.flags = branchFlags relative.flags)

def ambient (s : Cpu) : Cpu :=
  { s with regs := {}, rip := 0, flags := {df := s.flags.df}, mem := {}, oracle := .zero }

def ScalarFrame (before after : Cpu) : Prop :=
  after.mem = before.mem ∧ ambient after = ambient before ∧ after.regs.rsp = before.regs.rsp ∧
    after.regs.r14 = before.regs.r14 ∧ after.regs.r15 = before.regs.r15

theorem ScalarFrame.refl (s : Cpu) : ScalarFrame s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ScalarFrame.trans {a b c : Cpu} (ab : ScalarFrame a b) (bc : ScalarFrame b c) : ScalarFrame a c :=
  ⟨bc.1.trans ab.1, bc.2.1.trans ab.2.1, bc.2.2.1.trans ab.2.2.1,
    bc.2.2.2.1.trans ab.2.2.2.1, bc.2.2.2.2.trans ab.2.2.2.2⟩

def scalarSlots : List Nat :=
  [19, 22, 25, 31, 37, 41, 43, 47, 53, 55, 58, 62, 65, 68, 71, 75, 77, 80, 83, 85, 88, 92,
   95, 98, 101, 104, 106, 109]

theorem is_scalar_slot {pc : Nat} (low : 19 ≤ pc) (high : pc < 112) (member : pc ∈ offsets) :
    pc ∈ scalarSlots := by
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at member
  simp only [scalarSlots, List.mem_cons, List.not_mem_nil, or_false]
  omega

def scalarInstruction (pc : Nat) : Instr := instructions[offsets.idxOf pc]!

set_option maxRecDepth 5000 in
theorem scalar_site_decoded {pc : Nat} (member : pc ∈ scalarSlots) :
    pc < image.length ∧ pc ∈ offsets ∧ decode (image.drop pc) = some (scalarInstruction pc) := by
  have facts : ∀ i : Fin 28, scalarSlots[i.val]! < image.length ∧ scalarSlots[i.val]! ∈ offsets ∧
      decode (image.drop scalarSlots[i.val]!) = some (scalarInstruction scalarSlots[i.val]!) := by decide +kernel
  obtain ⟨i, fit, get⟩ := List.mem_iff_getElem.mp member
  have eq : scalarSlots[i]! = pc := by
    simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem fit, Option.getD_some] using get
  have checked := facts ⟨i, fit⟩
  rwa [eq] at checked

set_option maxRecDepth 5000 in
theorem scalar_fetch {base : Address} {s : Cpu} {pc : Nat} (loaded : ImageLoaded base s.mem)
    (here : s.rip = base + BitVec.ofNat 64 pc) (member : pc ∈ scalarSlots) : fetch base s = some (scalarInstruction pc) := by
  obtain ⟨within, valid, decoded⟩ := scalar_site_decoded member
  have position : (s.rip - base).toNat = pc := by
    rw [here, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by change pc < 127 at within; omega)
  change memoryImage base s.mem = image at loaded
  simp only [fetch, position, if_pos within, if_pos valid, loaded, decoded]

private theorem shift_df (k : ShiftKind) (sz : Size) (a res : Val) (n : Nat)
    (cfU ofU afU : Bool) (f : Flags) : (Flags.shiftFlags k sz a res n cfU ofU afU f).df = f.df := by
  unfold Flags.shiftFlags Flags.fromResult
  rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem scalar_frame {base : Address} {s : Cpu} {pc : Nat} (site : pc ∈ scalarSlots)
    (here : s.rip = base + BitVec.ofNat 64 pc) (running : s.ms = none)
    (canonicalSites : ∀ off : Address, off ∈ [37, 71, 101, 106] → canonical (base + off) = true) :
    ScalarFrame s (step (scalarInstruction pc) s) := by
  have c37 : canonical (base + 37#64) = true := canonicalSites 37 (by decide)
  have c71 : canonical (base + 71#64) = true := canonicalSites 71 (by decide)
  have c101 : canonical (base + 101#64) = true := canonicalSites 101 (by decide)
  have c106 : canonical (base + 106#64) = true := canonicalSites 106 (by decide)
  simp only [scalarSlots, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [scalarInstruction, offsets, List.idxOf_cons, instructions]
  all_goals simp [ScalarFrame, step, Cpu.stopped, running, wellFormed2, Operand.isMem,
    Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg,
    Regs.set, ambient, Cpu.undefBit, Oracle.draw, Flags.sub, Flags.inc, Flags.logic, shift_df,
    Flags.fromResult, here, BitVec.add_assoc, c37, c71, c101, c106]
  all_goals first | rfl | (split <;> try simp [ambient, Cpu.setFlags, Flags.sub, Flags.inc, Flags.logic,
    shift_df, Flags.fromResult, Cpu.setRip, Cpu.setReg, Regs.set, Cpu.undefBit, Oracle.draw, c37, c71, c101, c106])

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4500000 in
set_option linter.unusedSimpArgs false in
theorem scalar_step_match {base : Address} {real relative : Cpu} {pc : Nat} (site : pc ∈ scalarSlots)
    (relativePc : relative.rip = BitVec.ofNat 64 pc) (realRunning : real.ms = none) (relativeRunning : relative.ms = none)
    (canonicalSites : ∀ off : Address, off ∈ [37, 71, 101, 106] → canonical (base + off) = true)
    (agreement : ScalarMatch base real relative) :
    ScalarMatch base (step (scalarInstruction pc) real) (step (scalarInstruction pc) relative) := by
  obtain ⟨realPc, registers, flags⟩ := agreement
  have c37 := canonicalSites 37 (by decide)
  have c71 := canonicalSites 71 (by decide)
  have c101 := canonicalSites 101 (by decide)
  have c106 := canonicalSites 106 (by decide)
  have r37 : canonical 37#64 = true := by decide
  have r71 : canonical 71#64 = true := by decide
  have r101 : canonical 101#64 = true := by decide
  have r106 : canonical 106#64 = true := by decide
  simp only [scalarSlots, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [relativePc] at realPc registers flags
  all_goals try simp [liveRegisters, readsFlags, branchFlags, Regs.get] at registers flags
  all_goals simp [scalarInstruction, offsets, List.idxOf_cons, instructions]
  all_goals simp_all [ScalarMatch, step, Cpu.stopped, wellFormed2, Operand.isMem,
    Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked, Cc.eval, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Regs.get, Regs.set, Ea.addr, Ea.offset, Cpu.undefBit, Oracle.draw,
    Flags.sub, Flags.inc, Flags.logic, shift_df, Flags.fromResult, branchFlags,
    liveRegisters, readsFlags, BitVec.add_assoc, c37, c71, c101, c106, r37, r71, r101, r106]
  all_goals first | rfl | (split <;> try simp_all [liveRegisters, readsFlags, Regs.get])

end Discv5.LookupDistances.X86_64
