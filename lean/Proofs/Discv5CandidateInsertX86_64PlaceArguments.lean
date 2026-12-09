import Proofs.Discv5CandidateInsertX86_64ShiftRun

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
    Cpu.undefBit, Regs.get, Regs.set, Regs.get, Value.trunc, Value.writeView, Size.mask,
    Flags.logic, Flags.fromResult, Flags.addResult, Flags.subResult, Flags.sub,
    Flags.subCF, Value.uval, and_full, ambient, Discv5.CandidateFind.X86_64.ambient,
    Ea.addr, Ea.offset, Scale.toVal, Cpu.readMem, imulr_q, Flags.mulFlags, Value.isZero])

theorem scalePlace (s : Cpu) (live : s.ms = none) :
    Effect s (retire 49 s) {s.regs with r14 := (Value.imulPair .q s.regs.r12 112).1} (s.rip + 4) := by
  change Effect s (step ⟨.imulr .q .r14 (.reg .r12) (some 112), 4⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

theorem addressPlace (s : Cpu) (live : s.ms = none) :
    Effect s (retire 50 s) {s.regs with r14 := s.regs.rbx + s.regs.r14 + 56} (s.rip + 5) := by
  change Effect s (step ⟨.lea .q .r14 {base := some .rbx, index := some .r14, disp := 56}, 5⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

structure PlaceCall (initial s : Cpu) (index : Nat) : Prop where
  cursor : MutableCursor initial 54 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  indexReg : s.regs.r12 = BitVec.ofNat 64 index
  slotReg : s.regs.r14 = slot initial index
  source : s.regs.rsi = node initial
  destination : s.regs.rdi = slot initial index
  width : s.regs.rdx = 104#64

def placeArgumentsTrace (s : Cpu) : List Access :=
  [event s.rip 49, event s.rip 50, event s.rip 51, event s.rip 52, event s.rip 53]

theorem placeArguments {a : Authority} {initial s : Cpu} {index : Nat}
    (entry : Entry a initial) (start : ShiftDone initial s index) (bound : index < capacity) :
    ∃ t, Replay initial.rip (continuation initial) s (placeArgumentsTrace initial) t ∧
      PlaceCall initial t index ∧ t.mem = s.mem := by
  let u := retire 49 s
  have e49 := scalePlace s start.cursor.live
  have p49 := e49.atMutableSite entry start.cursor rfl (start.cursor.pc ▸ site_add _ 49 50 4 (by decide))
    (congrArg (fun p => (⟨p, 4, none, none⟩ : Access)) start.cursor.pc)
  let v := retire 50 u
  have e50 := addressPlace u p49.2.live
  have p50 := e50.atMutableSite entry p49.2 rfl (p49.2.pc ▸ site_add _ 50 51 5 (by decide))
    (congrArg (fun p => (⟨p, 5, none, none⟩ : Access)) p49.2.pc)
  have p51 := p50.2.moveAt (j := 52) entry .rdi .r14 3 rfl (by decide)
  have p52 := p51.2.moveAt (j := 53) entry .rsi .rbp 3 rfl (by decide)
  have p53 := p52.2.immAt (j := 54) entry .rdx 104 5 rfl (by decide)
  have address : v.regs.r14 = slot initial index := by
    rw [e50.regs, e49.regs, start.lookupReg, start.indexReg]
    change lookup initial + (Value.imulPair .q (BitVec.ofNat 64 index) 112#64).1 + 56#64 = _
    rw [Discv5.CandidateFind.X86_64.product index bound, BitVec.add_assoc]
    unfold slot Discv5.Reference.CandidateFind.slotAddress Discv5.Reference.CandidateFind.arrayOffset Discv5.Reference.CandidateFind.slotSize
    rw [BitVec.add_comm (BitVec.ofNat 64 (index * 112)) 56#64, ← BitVec.ofNat_add]
  refine ⟨_, p49.1.append (p50.1.append (p51.1.append (p52.1.append p53.1))), ⟨p53.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp only [movePC, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get, Value.trunc, Value.writeView, Size.mask]
  all_goals first | assumption | exact address | (change v.regs.rsp = _; rw [e50.regs, e49.regs]; exact start.stackPtr) | (change v.regs.r15 = _; rw [e50.regs, e49.regs]; exact start.scratchReg) | (change v.regs.rbx = _; rw [e50.regs, e49.regs]; exact start.lookupReg) | (change v.regs.rbp = _; rw [e50.regs, e49.regs]; exact start.nodeReg) | (change v.regs.r12 = _; rw [e50.regs, e49.regs]; exact start.indexReg) | (change v.mem = _; rw [e50.mem, e49.mem]) | decide

end Discv5.CandidateInsert.X86_64
