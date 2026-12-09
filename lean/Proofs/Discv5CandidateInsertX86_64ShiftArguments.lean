import Proofs.Discv5CandidateInsertX86_64ShiftLoop

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

private theorem and_full (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
private theorem imulr_q : imulrEncodable .q = true := by decide
local macro "simp_compute" h:ident : tactic => `(tactic|
  simp [step, Cpu.stopped, $h:term, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
    Flags.logic, Flags.fromResult, Flags.addResult, Flags.subResult, Flags.sub,
    Flags.subCF, Value.uval, and_full, ambient, Discv5.CandidateFind.X86_64.ambient,
    Ea.addr, Ea.offset, Scale.toVal, Cpu.readMem, imulr_q, Flags.mulFlags, Value.isZero])

theorem decrementShift (s : Cpu) (live : s.ms = none) :
    Effect s (retire 42 s) {s.regs with r13 := s.regs.r13 - 1} (s.rip + 3) := by
  change Effect s (step ⟨.un .dec .q (.reg .r13), 3⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

theorem scaleShift (s : Cpu) (live : s.ms = none) :
    Effect s (retire 43 s) {s.regs with rsi := (Value.imulPair .q s.regs.r13 112).1} (s.rip + 4) := by
  change Effect s (step ⟨.imulr .q .rsi (.reg .r13) (some 112), 4⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

theorem shiftDestination (s : Cpu) (live : s.ms = none) :
    Effect s (retire 45 s) {s.regs with rdi := s.regs.rsi + 112} (s.rip + 4) := by
  change Effect s (step ⟨.lea .q .rdi {base := some .rsi, disp := 112}, 4⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

structure ShiftCall (initial s : Cpu) (index next : Nat) : Prop where
  cursor : MutableCursor initial 47 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  shiftReg : s.regs.r13 = BitVec.ofNat 64 (next - 1)
  indexReg : s.regs.r12 = BitVec.ofNat 64 index
  source : s.regs.rsi = slot initial (next - 1)
  destination : s.regs.rdi = slot initial next
  width : s.regs.rdx = 112#64

def shiftArgumentsTrace (s : Cpu) : List Access :=
  [event s.rip 42, event s.rip 43, event s.rip 44, event s.rip 45, event s.rip 46]

theorem shiftArguments {a : Authority} {initial s : Cpu} {index next : Nat}
    (entry : Entry a initial) (cursor : MutableCursor initial 42 s)
    (stack : s.regs.rsp = spillAddress initial 7) (scratch : s.regs.r15 = scratch initial)
    (lookupReg : s.regs.rbx = lookup initial) (nodeReg : s.regs.rbp = node initial)
    (shiftReg : s.regs.r13 = BitVec.ofNat 64 next) (indexReg : s.regs.r12 = BitVec.ofNat 64 index)
    (positive : 0 < next) (bound : next < capacity) :
    ∃ t, Replay initial.rip (continuation initial) s (shiftArgumentsTrace initial) t ∧ ShiftCall initial t index next ∧ t.mem = s.mem := by
  let u := retire 42 s
  have e42 := decrementShift s cursor.live
  have p42 := e42.atMutableSite entry cursor rfl (cursor.pc ▸ site_add _ 42 43 3 (by decide))
    (congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) cursor.pc)
  let v := retire 43 u
  have e43 := scaleShift u p42.2.live
  have p43 := e43.atMutableSite entry p42.2 rfl (p42.2.pc ▸ site_add _ 43 44 4 (by decide))
    (congrArg (fun p => (⟨p, 4, none, none⟩ : Access)) p42.2.pc)
  let w := retire 44 v
  have same : instructionAt 44 = instructionAt 27 := by decide +kernel
  have e44 : Effect v w {v.regs with rsi := v.regs.rbx + v.regs.rsi + 56} (v.rip + 5) := by
    simpa only [w, retire, same] using addressSlot v p43.2.live
  have p44 := e44.atMutableSite entry p43.2 rfl (p43.2.pc ▸ site_add _ 44 45 5 (by decide))
    (congrArg (fun p => (⟨p, 5, none, none⟩ : Access)) p43.2.pc)
  let x := retire 45 w
  have e45 := shiftDestination w p44.2.live
  have p45 := e45.atMutableSite entry p44.2 rfl (p44.2.pc ▸ site_add _ 45 46 4 (by decide))
    (congrArg (fun p => (⟨p, 4, none, none⟩ : Access)) p44.2.pc)
  have p46 := p45.2.immAt (j := 47) entry .rdx 112 5 rfl (by decide)
  have decremented : u.regs.r13 = BitVec.ofNat 64 (next - 1) := by
    rw [e42.regs, shiftReg]
    have decomp : BitVec.ofNat 64 next = BitVec.ofNat 64 (next - 1) + 1#64 := by
      rw [← BitVec.ofNat_add, show next - 1 + 1 = next by omega]
    change BitVec.ofNat 64 next - 1#64 = _
    rw [decomp, BitVec.add_sub_cancel]
  have source : w.regs.rsi = slot initial (next - 1) := by
    rw [e44.regs, e43.regs, e42.regs]
    change s.regs.rbx + (Value.imulPair .q (s.regs.r13 - 1) 112#64).1 + 56#64 = _
    rw [← show u.regs.r13 = s.regs.r13 - 1 from congrArg Regs.r13 e42.regs, decremented, lookupReg,
      Discv5.CandidateFind.X86_64.product (next - 1) (by change next < Discv5.Reference.CandidateFind.capacity at bound; omega), BitVec.add_assoc]
    unfold slot Discv5.Reference.CandidateFind.slotAddress Discv5.Reference.CandidateFind.arrayOffset Discv5.Reference.CandidateFind.slotSize
    rw [BitVec.add_comm (BitVec.ofNat 64 ((next - 1) * 112)) 56#64, ← BitVec.ofNat_add]
  have destination : x.regs.rdi = slot initial next := by
    rw [e45.regs, source]
    unfold slot Discv5.Reference.CandidateFind.slotAddress Discv5.Reference.CandidateFind.arrayOffset Discv5.Reference.CandidateFind.slotSize
    change lookup initial + BitVec.ofNat 64 (56 + (next - 1) * 112) + 112#64 = _
    rw [BitVec.add_assoc, show (112#64 : Val) = BitVec.ofNat 64 112 from rfl, ← BitVec.ofNat_add]
    have indexEq : 56 + (next - 1) * 112 + 112 = 56 + next * 112 := by omega
    rw [indexEq]
  refine ⟨_, p42.1.append (p43.1.append (p44.1.append (p45.1.append p46.1))), ⟨p46.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change x.regs.rsp = _; rw [e45.regs, e44.regs, e43.regs, e42.regs]; exact stack
  · change x.regs.r15 = _; rw [e45.regs, e44.regs, e43.regs, e42.regs]; exact scratch
  · change x.regs.rbx = _; rw [e45.regs, e44.regs, e43.regs, e42.regs]; exact lookupReg
  · change x.regs.rbp = _; rw [e45.regs, e44.regs, e43.regs, e42.regs]; exact nodeReg
  · change x.regs.r13 = _; rw [e45.regs, e44.regs, e43.regs]; exact decremented
  · change x.regs.r12 = _; rw [e45.regs, e44.regs, e43.regs, e42.regs]; exact indexReg
  · change x.regs.rsi = _; rw [e45.regs]; exact source
  · exact destination
  · rfl
  · change x.mem = s.mem
    rw [e45.mem, e44.mem, e43.mem, e42.mem]

end Discv5.CandidateInsert.X86_64
