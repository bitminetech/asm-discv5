import Proofs.Discv5CandidateInsertX86_64ScanGuard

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

theorem scaleSlot (s : Cpu) (live : s.ms = none) :
    Effect s (retire 26 s) {s.regs with rsi := (Value.imulPair .q s.regs.r12 112).1} (s.rip + 4) := by
  change Effect s (step ⟨.imulr .q .rsi (.reg .r12) (some 112), 4⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

theorem addressSlot (s : Cpu) (live : s.ms = none) :
    Effect s (retire 27 s) {s.regs with rsi := s.regs.rbx + s.regs.rsi + 56} (s.rip + 5) := by
  change Effect s (step ⟨.lea .q .rsi {base := some .rbx, index := some .rsi, disp := 56}, 5⟩ s) _ _
  constructor <;> simp_compute live <;> rfl

structure CloserCall (initial s : Cpu) (index : Nat) : Prop where
  cursor : Cursor initial 30 s
  stackPtr : s.regs.rsp = spillAddress initial 7
  scratchReg : s.regs.r15 = scratch initial
  lookupReg : s.regs.rbx = lookup initial
  nodeReg : s.regs.rbp = node initial
  countReg : s.regs.r13 = initial.mem.readSize .q (countAddress initial)
  indexReg : s.regs.r12 = BitVec.ofNat 64 index
  left : s.regs.rdi = node initial
  right : s.regs.rsi = slot initial index
  target : s.regs.rdx = lookup initial

def closerSetupTrace (s : Cpu) : List Access :=
  [event s.rip 26, event s.rip 27, event s.rip 28, event s.rip 29]

theorem closerSetup {a : Authority} {initial s : Cpu} (entry : Entry a initial) {index : Nat}
    (within : index < count initial) (start : ScanState initial s 26 index) :
    ∃ t, Replay initial.rip (continuation initial) s (closerSetupTrace initial) t ∧ CloserCall initial t index := by
  have bounded : index < Discv5.Reference.CandidateFind.capacity := Nat.lt_of_lt_of_le within entry.countLimit
  let u := retire 26 s
  have e26 := scaleSlot s start.cursor.live
  have p26 := e26.atSite entry start.cursor rfl (start.cursor.pc ▸ site_add initial.rip 26 27 4 (by decide))
    (congrArg (fun p => (⟨p, 4, none, none⟩ : Access)) start.cursor.pc)
  let v := retire 27 u
  have e27 := addressSlot u p26.2.live
  have p27 := e27.atSite entry p26.2 rfl (p26.2.pc ▸ site_add initial.rip 27 28 5 (by decide))
    (congrArg (fun p => (⟨p, 5, none, none⟩ : Access)) p26.2.pc)
  have ptr : v.regs.rsi = slot initial index := by
    rw [e27.regs, e26.regs]
    change s.regs.rbx + (Value.imulPair .q s.regs.r12 112#64).1 + 56#64 = _
    rw [start.indexReg, start.lookupReg, Discv5.CandidateFind.X86_64.product index bounded, BitVec.add_assoc]
    unfold slot Discv5.Reference.CandidateFind.slotAddress Discv5.Reference.CandidateFind.arrayOffset Discv5.Reference.CandidateFind.slotSize
    rw [BitVec.add_comm (BitVec.ofNat 64 (index * 112)) 56#64, ← BitVec.ofNat_add]
  have p28 := p27.2.moveAt (j := 29) entry .rdi .rbp 3 rfl (by decide)
  have p29 := p28.2.moveAt (j := 30) entry .rdx .rbx 3 rfl (by decide)
  refine ⟨_, p26.1.append (p27.1.append (p28.1.append p29.1)), p29.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change v.regs.rsp = _
    rw [e27.regs, e26.regs]
    exact start.stackPtr
  · change v.regs.r15 = _
    rw [e27.regs, e26.regs]
    exact start.scratchReg
  · change v.regs.rbx = _
    rw [e27.regs, e26.regs]
    exact start.lookupReg
  · change v.regs.rbp = _
    rw [e27.regs, e26.regs]
    exact start.nodeReg
  · change v.regs.r13 = _
    rw [e27.regs, e26.regs]
    exact start.countReg
  · change v.regs.r12 = _
    rw [e27.regs, e26.regs]
    exact start.indexReg
  · change v.regs.rbp = _
    rw [e27.regs, e26.regs]
    exact start.nodeReg
  · exact ptr
  · change v.regs.rbx = _
    rw [e27.regs, e26.regs]
    exact start.lookupReg

end Discv5.CandidateInsert.X86_64
