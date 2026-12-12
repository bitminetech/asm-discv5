import ImportedProofs.Discv5PacketDecode.X86_64.StaticFields

namespace Discv5.PacketDecode.X86_64

open X86

def compareWord (left right : Operand) (len : Nat) : Instr := ⟨.bin .cmp .q left right, len⟩

def compareFlag : Instr := compareWord (.mem (adr .rsp 1040)) (.imm 1) 9
def skipLength : Instr := ⟨.jcc .e 10, 2⟩
def compareMinMessage : Instr := compareWord (.reg .rcx) (.imm 48) 4
def rejectShortMessage : Instr := ⟨.jcc .b 397, 6⟩
def compareAvailable : Instr := compareWord (.reg .rax) (.reg .rcx) 3
def rejectBeyondMessage : Instr := ⟨.jcc .a 388, 6⟩
def compareCap : Instr := compareWord (.reg .rax) (.imm 473) 6
def rejectOverMask : Instr := ⟨.jcc .a 376, 6⟩

set_option maxRecDepth 12000 in
theorem envelope_decoded :
    [318, 327, 329, 333, 339, 342, 348, 354].map (decode archiveTemplate) =
      [compareFlag, skipLength, compareMinMessage, rejectShortMessage, compareAvailable, rejectBeyondMessage,
        compareCap, rejectOverMask].map some := by
  decide +kernel

def envelopeRejected (flag remaining count : Val) : Prop :=
  (flag ≠ 1#64 ∧ remaining.toNat < 48) ∨ remaining.toNat < count.toNat ∨ 473 < count.toNat

instance (flag remaining count : Val) : Decidable (envelopeRejected flag remaining count) :=
  inferInstanceAs (Decidable ((flag ≠ 1#64 ∧ remaining.toNat < 48) ∨ remaining.toNat < count.toNat ∨
    473 < count.toNat))

theorem envelope_rejection_iff (flag remaining count : Val) (size : Nat) (valid : 63 ≤ size)
    (rest : remaining.toNat = size - 39) :
    envelopeRejected flag remaining count ↔
      (flag ≠ 1#64 ∧ size < 87) ∨ size < 39 + count.toNat ∨ 473 < count.toNat := by
  unfold envelopeRejected
  rw [rest]
  by_cases one : flag = 1#64 <;> simp [one] <;> omega

private theorem cmp_flag_state (s : Cpu) (live : s.ms = none) :
    step compareFlag s = {s with
      flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .rsp + 1040#64)) 1 s.flags
      rip := s.rip + 9#64} := by
  simp [compareFlag, compareWord, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked,
    adr, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip]

private theorem cmp_immediate_state (s : Cpu) (live : s.ms = none) (reg : GPR) (n : Val) (len : Nat) :
    step (compareWord (.reg reg) (.imm n) len) s = {s with
      flags := Flags.sub .q (s.regs.get reg) n s.flags
      rip := s.rip + BitVec.ofNat 64 len} := by
  rw [compareWord, step_cmp_reg_imm _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q]

private theorem cmp_register_state (s : Cpu) (live : s.ms = none) (left right : GPR) (len : Nat) :
    step (compareWord (.reg left) (.reg right) len) s = {s with
      flags := Flags.sub .q (s.regs.get left) (s.regs.get right) s.flags
      rip := s.rip + BitVec.ofNat 64 len} := by
  rw [compareWord, step_cmp_reg_reg _ _ _ live]
  simp [Cpu.getReg, Value.trunc_q]

private theorem below_decision (left right : Val) (flags : Flags) :
    Cc.b.eval (Flags.sub .q left right flags) = decide (left.toNat < right.toNat) := by
  simp [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

private theorem equal_decision (left right : Val) (flags : Flags) :
    Cc.e.eval (Flags.sub .q left right flags) = (left == right) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, BitVec.sub_eq_iff_eq_add]

def envelopeGuard (s : Cpu) : Cpu :=
  let flag := s.mem.readSize .q (s.regs.get .rsp + 1040#64)
  let available := s.regs.get .rcx
  let length := s.regs.get .rax
  let comparedFlag := runLinear [compareFlag, skipLength] s
  let checkedLength := if flag = 1#64 then comparedFlag
    else runLinear [compareMinMessage, rejectShortMessage] comparedFlag
  if flag ≠ 1#64 ∧ available.toNat < 48 then checkedLength
  else
    let checkedAvailable := runLinear [compareAvailable, rejectBeyondMessage] checkedLength
    if available.toNat < length.toNat then checkedAvailable
    else runLinear [compareCap, rejectOverMask] checkedAvailable

set_option maxRecDepth 12000 in
theorem envelope_state (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 318#64)
    (checkAvailable : canonical (base + 339#64) = true)
    (reject : canonical (base + 736#64) = true) :
    let out := envelopeGuard s
    out.rip = (if envelopeRejected (s.mem.readSize .q (s.regs.get .rsp + 1040#64))
      (s.regs.get .rcx) (s.regs.get .rax) then base + 736#64 else base + 360#64) ∧
    out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  let flag := s.mem.readSize .q (s.regs.get .rsp + 1040#64)
  let available := s.regs.get .rcx
  let length := s.regs.get .rax
  let a := step compareFlag s
  have aEq : a = {s with flags := Flags.sub .q flag 1 s.flags, rip := base + 327#64} := by
    change step compareFlag s = _
    rw [cmp_flag_state _ live, pc, BitVec.add_assoc]
    rfl
  let b := step skipLength a
  have bEq : b = {a with rip := if flag = 1#64 then base + 339#64 else base + 329#64} := by
    have jump := step_jcc (s := a) (len := 2) .e 10
      (by rw [aEq]; exact live) (fun _ => by rw [aEq]; simpa only [BitVec.add_assoc] using checkAvailable)
    change b = _ at jump
    rw [jump, aEq]
    simp [equal_decision, beq_iff_eq, BitVec.add_assoc]
  let c := if flag = 1#64 then b else runLinear [compareMinMessage, rejectShortMessage] b
  have cEq : c.rip = (if flag ≠ 1#64 ∧ available.toNat < 48 then base + 736#64 else base + 339#64) ∧
      c.regs = s.regs ∧ c.mem = s.mem ∧ c.ms = none := by
    by_cases challenge : flag = 1#64
    · simp [c, bEq, aEq, challenge, live]
    · have bPC : b.rip = base + 329#64 := by rw [bEq]; simp [challenge]
      have bLive : b.ms = none := by rw [bEq, aEq]; exact live
      let compared := step compareMinMessage b
      have comparedEq : compared =
          {b with flags := Flags.sub .q available 48 b.flags, rip := base + 333#64} := by
        change step compareMinMessage b = _
        rw [compareMinMessage, cmp_immediate_state _ bLive, bPC]
        have reg : b.regs.get .rcx = available := by rw [bEq, aEq]
        simp [reg, BitVec.add_assoc]
      have jump := step_jcc (s := compared) (len := 6) .b 397
        (by rw [comparedEq]; exact bLive) (fun _ => by rw [comparedEq]; simpa only [BitVec.add_assoc] using reject)
      change step rejectShortMessage compared = _ at jump
      simp only [c, if_neg challenge]
      change (step rejectShortMessage compared).rip = _ ∧
        (step rejectShortMessage compared).regs = _ ∧
        (step rejectShortMessage compared).mem = _ ∧ (step rejectShortMessage compared).ms = _
      rw [jump, comparedEq, bEq, aEq]
      simp [below_decision, challenge, BitVec.add_assoc, live]
  have guardEq : envelopeGuard s = if flag ≠ 1#64 ∧ available.toNat < 48 then c else
      let d := runLinear [compareAvailable, rejectBeyondMessage] c
      if available.toNat < length.toNat then d else runLinear [compareCap, rejectOverMask] d := rfl
  change let out := envelopeGuard s
    out.rip = (if envelopeRejected flag available length then base + 736#64 else base + 360#64) ∧
    out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none
  rw [guardEq]
  by_cases short : flag ≠ 1#64 ∧ available.toNat < 48
  · simpa [envelopeRejected, short] using cEq
  · rw [if_neg short] at cEq ⊢
    let compared := step compareAvailable c
    have comparedEq : compared = {c with
      flags := Flags.sub .q length available c.flags
      rip := base + 342#64} := by
      change step compareAvailable c = _
      rw [compareAvailable, cmp_register_state _ cEq.2.2.2, cEq.1, cEq.2.1]
      simp [length, available, BitVec.add_assoc]
    let d := step rejectBeyondMessage compared
    have jump := step_jcc (s := compared) (len := 6) .a 388
      (by rw [comparedEq]; exact cEq.2.2.2) (fun _ => by rw [comparedEq]; simpa only [BitVec.add_assoc] using reject)
    change d = _ at jump
    have dEq : d = {compared with rip := if available.toNat < length.toNat then base + 736#64
        else base + 348#64} := by
      rw [jump, comparedEq]
      simp [above64, BitVec.add_assoc]
    rw [show runLinear [compareAvailable, rejectBeyondMessage] c = d from rfl]
    by_cases over : available.toNat < length.toNat
    · simp [dEq, comparedEq, cEq.2.1, cEq.2.2.1, cEq.2.2.2, envelopeRejected, over]
    · have dLive : d.ms = none := by rw [dEq, comparedEq]; exact cEq.2.2.2
      let cap := step compareCap d
      have capEq : cap = {d with flags := Flags.sub .q length 473 d.flags, rip := base + 354#64} := by
        change step compareCap d = _
        rw [compareCap, cmp_immediate_state _ dLive, dEq, comparedEq]
        simp [over, cEq.2.1, length, BitVec.add_assoc]
      have jump := step_jcc (s := cap) (len := 6) .a 376
        (by rw [capEq]; exact dLive) (fun _ => by rw [capEq]; simpa only [BitVec.add_assoc] using reject)
      change step rejectOverMask cap = _ at jump
      simp only [if_neg over]
      change (step rejectOverMask cap).rip = _ ∧ (step rejectOverMask cap).regs = _ ∧
        (step rejectOverMask cap).mem = _ ∧ (step rejectOverMask cap).ms = _
      rw [jump, capEq, dEq, comparedEq]
      simp [above64, BitVec.add_assoc, envelopeRejected, short, over, cEq.2.1, cEq.2.2.1, cEq.2.2.2]

end Discv5.PacketDecode.X86_64
