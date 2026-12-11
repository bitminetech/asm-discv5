import Std.Tactic.BVDecide
import Proofs.Discv5BucketX86_64Memory
import Proofs.Discv5ShellNowX86_64WindowsMemory
import Proofs.Discv5ShellNowX86_64WindowsFetch
import Proofs.Discv5BucketX86_64Execute

set_option maxRecDepth 4000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline

theorem import_effect (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.mem.readSize .q (s.rip + 6 + 5378)) = true) :
    step importInstruction s = s.setRip (s.mem.readSize .q (s.rip + 6 + 5378)) := by
  simp [importInstruction, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem,
    Ea.addr, Ea.offset, Cpu.setRipChecked]
  split <;> simp_all [Cpu.setRip]


def reserved (s : Cpu) : Cpu :=
  (((s.setFlags (Flags.sub .q s.regs.rsp 40 s.flags)).setReg .q .rsp
    (s.regs.rsp - 40)).setRip (s.rip + 4))

theorem reserve_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ s = reserved s := by
  exact Discv5.Bucket.X86_64.immediate_sub s .rsp 40 4 live

theorem reserved_pc (s : Cpu) : (reserved s).rip = s.rip + 4 := by rfl

theorem reserved_sp (s : Cpu) : (reserved s).regs.rsp = s.regs.rsp - 40 := by
  simp [reserved, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Value.writeView]

theorem reserved_live (s : Cpu) : (reserved s).ms = s.ms := by rfl


def arguments (s : Cpu) : Cpu :=
  ((reserved s).setReg .q .rcx (s.regs.rsp - 8)).setRip (s.rip + 9)

theorem arguments_pc (s : Cpu) : (arguments s).rip = s.rip + 9 := rfl

theorem arguments_sp (s : Cpu) : (arguments s).regs.rsp = s.regs.rsp - 40 := reserved_sp s

theorem arguments_live (s : Cpu) : (arguments s).ms = s.ms := rfl

theorem arguments_mem (s : Cpu) : (arguments s).mem = s.mem := rfl

theorem arguments_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .rcx outputOperand, 5⟩ (reserved s) = arguments s := by
  have addr : s.regs.rsp - 40#64 + 32#64 = s.regs.rsp - 8#64 := by bv_decide
  simp [step, Cpu.stopped, reserved_live, live, outputOperand, Ea.addr, Ea.offset,
    arguments, Cpu.getReg, Regs.get, reserved_sp, reserved_pc, addr, BitVec.add_assoc]

def called (s : Cpu) : Cpu :=
  ((arguments s).push .q (s.rip + 14)).setRip ((importCode s.rip).base)

theorem called_pc (s : Cpu) : (called s).rip = (importCode s.rip).base := by rfl

theorem called_sp (s : Cpu) : (called s).regs.rsp = s.regs.rsp - 48 := by
  simp [called, Cpu.setRip, Cpu.push, Cpu.writeMem, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView, arguments, reserved, Cpu.setFlags, Size.bytes]
  bv_decide

theorem called_live (s : Cpu) : (called s).ms = s.ms := by rfl

theorem called_rcx (s : Cpu) : (called s).regs.rcx = s.regs.rsp - 8 := rfl

theorem called_output (s : Cpu) : (called s).regs.rcx = (called s).regs.rsp + 40 := by
  rw [called_rcx, called_sp]
  bv_decide

theorem call_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (importCode s.rip).base = true) :
    step ⟨.call (.rel 3858), 5⟩ (arguments s) = called s := by
  have live' : (arguments s).ms = none := by simpa [arguments_live] using live
  have target' : canonical ((arguments s).rip + 5 + 3858) = true := by
    simpa [arguments_pc, importCode, BitVec.add_assoc] using target
  rw [Discv5.Bucket.X86_64.call_effect _ _ live' target']
  simp [called, arguments_pc, importCode, BitVec.add_assoc]


theorem reserved_mem (s : Cpu) : (reserved s).mem = s.mem := by rfl

theorem call_frame {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (a : Val) (outside : ¬(frame s.regs.rsp).Contains a) :
    (called s).mem.read a = s.mem.read a := by
  change ((arguments s).mem.writeSize .q ((arguments s).regs.rsp - 8) (s.rip + 14)).read a = _
  rw [arguments_mem, arguments_sp]
  have address : s.regs.rsp - 40 - 8 = s.regs.rsp - 48 := by bv_decide
  rw [address]
  unfold Mem.writeSize
  apply Discv5.ENREndpoint.X86_64.writeN_frame
  intro j fit eq
  change j < 8 at fit
  apply outside
  rw [eq]
  exact Discv5.ENREndpoint.X86_64.region_offset _ e.frameValid j (by
    change j < 48
    omega)

theorem called_main_stable {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    CodeStable s (called s) := by
  intro a inside
  apply call_frame e a
  intro frame
  exact (e.frameSeparate a frame).1 inside

theorem called_import_stable {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    ImportStable s (called s) := by
  intro a inside
  apply call_frame e a
  intro frame
  exact (e.frameSeparate a frame).2.1 inside

theorem called_slot {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    (called s).mem.readSize .q (importSlot s.rip).base = api := by
  rw [← e.slotValue]
  apply Mem.readN_congr
  intro j fits
  apply call_frame e
  intro frame
  apply (e.frameSeparate _ frame).2.2.1
  exact Discv5.ENREndpoint.X86_64.region_offset _ e.slotValid j (by
    change j < 8 at fits
    exact fits)

theorem called_target {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    (called s).mem.readSize .q ((called s).rip + 6 + 5378) = api := by
  have addr : (called s).rip + 6 + 5378 = (importSlot s.rip).base := by
    simp [called_pc, importCode, importSlot, BitVec.add_assoc]
  rw [addr, called_slot e]

theorem jump_import {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    step importInstruction (called s) = (called s).setRip api := by
  have live : (called s).ms = none := by simpa [called_live] using e.live
  have canon : canonical ((called s).mem.readSize .q ((called s).rip + 6 + 5378)) = true := by
    rw [called_target e]
    exact e.apiExecutable.1
  rw [import_effect _ live canon, called_target e]

theorem called_return (s : Cpu) :
    (called s).mem.readSize .q (called s).regs.rsp = s.rip + 14 := by
  rw [called_sp]
  change ((arguments s).mem.writeSize .q ((arguments s).regs.rsp - 8) (s.rip + 14)).readSize .q (s.regs.rsp - 48) = _
  rw [arguments_mem, arguments_sp]
  have address : s.regs.rsp - 40 - 8 = s.regs.rsp - 48 := by bv_decide
  rw [address]
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

def returned (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  c.finish ((called s).setRip api)

theorem returned_pc (api : Val) (c : Completion) (s : Cpu) :
    (returned api c s).rip = s.rip + 14 := by
  rw [returned, Completion.finish_rip]
  exact called_return s

theorem returned_sp (api : Val) (c : Completion) (s : Cpu) :
    (returned api c s).regs.rsp = s.regs.rsp - 40 := by
  change (called s).regs.rsp + 8 = _
  rw [called_sp]
  bv_decide

theorem returned_rax (api : Val) (c : Completion) (s : Cpu) :
    (returned api c s).regs.rax = c.rax := by rfl

theorem returned_live (api : Val) (c : Completion) (s : Cpu) :
    (returned api c s).ms = s.ms := by exact called_live s


theorem homeByte {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (j : Fin 32) :
    (frame s.regs.rsp).Contains (s.regs.rsp - 48 + 8 + BitVec.ofNat 64 j.val) := by
  rw [BitVec.add_assoc, show (8 : Val) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact Discv5.ENREndpoint.X86_64.region_offset _ e.frameValid _ (by
    change 8 + j.val < 48
    have := j.isLt
    omega)

theorem outputByte {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (j : Nat) (fit : j < 8) :
    (frame s.regs.rsp).Contains (s.regs.rsp - 8 + BitVec.ofNat 64 j) := by
  have start : s.regs.rsp - 8 = s.regs.rsp - 48 + 40 := by bv_decide
  rw [start, BitVec.add_assoc, show (40 : Val) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add]
  exact Discv5.ENREndpoint.X86_64.region_offset _ e.frameValid _ (by
    change 40 + j < 48
    omega)

theorem returned_memory (api : Val) (c : Completion) (s : Cpu) :
    (returned api c s).mem =
      (c.writeHome (s.regs.rsp - 48) (called s).mem).writeSize .q (s.regs.rsp - 8) c.value := by
  change (c.writeHome (called s).regs.rsp (called s).mem).writeSize .q (called s).regs.rcx c.value = _
  rw [called_sp, called_rcx]

theorem returned_frame {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (c : Completion) (a : Val) (outside : ¬(frame s.regs.rsp).Contains a) :
    (returned api c s).mem.read a = s.mem.read a := by
  rw [returned_memory]
  have safe (j : Nat) (fit : j < 8) : a ≠ s.regs.rsp - 8 + BitVec.ofNat 64 j := by
    intro equal
    exact outside (equal ▸ outputByte e j fit)
  rw [show ((c.writeHome (s.regs.rsp - 48) (called s).mem).writeSize .q
      (s.regs.rsp - 8) c.value).read a = (c.writeHome (s.regs.rsp - 48) (called s).mem).read a from
    Discv5.ENREndpoint.X86_64.writeN_frame _ _ _ _ 8 safe, homeWrites_frame]
  · exact call_frame e a outside
  · intro j eq
    apply outside
    rw [eq]
    exact homeByte e j

def loadInstruction : Instr := ⟨.mov .q (.reg .rax) (.mem outputOperand), 5⟩

def loaded (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  (((returned api c s).setReg .q .rax c.value).setRip (s.rip + 19))

theorem loaded_pc (api : Val) (c : Completion) (s : Cpu) :
    (loaded api c s).rip = s.rip + 19 := rfl

theorem loaded_sp (api : Val) (c : Completion) (s : Cpu) :
    (loaded api c s).regs.rsp = s.regs.rsp - 40 := returned_sp api c s

theorem loaded_mem (api : Val) (c : Completion) (s : Cpu) :
    (loaded api c s).mem = (returned api c s).mem := rfl

theorem loaded_live (api : Val) (c : Completion) (s : Cpu) :
    (loaded api c s).ms = s.ms := rfl

theorem loaded_value (api : Val) (c : Completion) (s : Cpu) :
    (loaded api c s).regs.rax = c.value := rfl

theorem load_effect {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    step loadInstruction (returned api c s) = loaded api c s := by
  have address : s.regs.rsp - 40#64 + 32#64 = s.regs.rsp - 8#64 := by bv_decide
  have read : (returned api c s).mem.readSize .q (s.regs.rsp - 8#64) = c.value := by
    rw [returned_memory]
    exact Discv5.Bucket.X86_64.read_write_word _ _ _
  have canon : canonical (s.regs.rsp - 8) = true := by
    exact (e.readGrant (s.regs.rsp - 8) (Or.inl (by simpa using outputByte e 0 (by decide)))).2
  simp [loadInstruction, outputOperand, loaded, step, Cpu.stopped, returned_live, e.live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset,
    Regs.get, returned_pc, returned_sp, address, canon, Cpu.writeOperand, BitVec.add_assoc]
  rw [read]

def cleared (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩ (loaded api c s)
def divisor (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  step ⟨.mov .d (.reg .rcx) (.imm 10000),5⟩ (cleared api c s)
def divided (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  step ⟨.muldiv .div .q (.reg .rcx),3⟩ (divisor api c s)

theorem quotient (value : Val) :
    Value.divPairU .q 0 value 10000 =
      some (BitVec.ofNat 64 (value.toNat / 10000), BitVec.ofNat 64 (value.toNat % 10000)) := by
  have bound : ¬value.toNat / 10000 ≥ 2^64 := by
    have h := value.isLt
    have d := Nat.div_le_self value.toNat 10000
    omega
  simp [Value.divPairU, Value.dividendU, Value.uval, Size.bits, bound]

theorem clear_info (u : Cpu) (live : u.ms = none) :
    let v := step ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩ u
    v.ms = none ∧ v.rip = u.rip + 2 ∧ v.mem = u.mem ∧ v.regs.rsp = u.regs.rsp ∧
    v.regs.rax = u.regs.rax ∧ v.regs.rdx = 0 := by
  simp [step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setReg,
    Cpu.setFlags, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand, Regs.set, Regs.get, Value.writeView, Value.trunc]

theorem divisor_info (u : Cpu) (live : u.ms = none) :
    let v := step ⟨.mov .d (.reg .rcx) (.imm 10000),5⟩ u
    v.ms = none ∧ v.rip = u.rip + 5 ∧ v.mem = u.mem ∧ v.regs.rsp = u.regs.rsp ∧
    v.regs.rax = u.regs.rax ∧ v.regs.rdx = u.regs.rdx ∧ v.regs.rcx = 10000 := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask]

theorem before_divide {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (cleared api c s).ms = none ∧ (cleared api c s).rip = s.rip + 21 ∧
    (cleared api c s).mem = (returned api c s).mem ∧ (cleared api c s).regs.rsp = s.regs.rsp - 40 ∧
    (divisor api c s).ms = none ∧ (divisor api c s).rip = s.rip + 26 ∧
    (divisor api c s).mem = (returned api c s).mem ∧ (divisor api c s).regs.rsp = s.regs.rsp - 40 ∧
    (divisor api c s).regs.rax = c.value ∧ (divisor api c s).regs.rdx = 0 ∧
    (divisor api c s).regs.rcx = 10000 := by
  have live : (loaded api c s).ms = none := by simpa [loaded_live] using e.live
  have h := clear_info (loaded api c s) live
  change (cleared api c s).ms = none ∧ (cleared api c s).rip = (loaded api c s).rip + 2 ∧
    (cleared api c s).mem = (loaded api c s).mem ∧ (cleared api c s).regs.rsp = (loaded api c s).regs.rsp ∧
    (cleared api c s).regs.rax = (loaded api c s).regs.rax ∧ (cleared api c s).regs.rdx = 0 at h
  have k := divisor_info (cleared api c s) h.1
  change (divisor api c s).ms = none ∧ (divisor api c s).rip = (cleared api c s).rip + 5 ∧
    (divisor api c s).mem = (cleared api c s).mem ∧ (divisor api c s).regs.rsp = (cleared api c s).regs.rsp ∧
    (divisor api c s).regs.rax = (cleared api c s).regs.rax ∧ (divisor api c s).regs.rdx = (cleared api c s).regs.rdx ∧
    (divisor api c s).regs.rcx = 10000 at k
  simp only [loaded_pc, loaded_mem, loaded_sp, loaded_value] at h
  refine ⟨h.1, ?_, h.2.2.1, h.2.2.2.1, k.1, ?_, k.2.2.1.trans h.2.2.1,
    k.2.2.2.1.trans h.2.2.2.1, k.2.2.2.2.1.trans h.2.2.2.2.1,
    k.2.2.2.2.2.1.trans h.2.2.2.2.2, k.2.2.2.2.2.2⟩
  · simpa [BitVec.add_assoc] using h.2.1
  · rw [k.2.1, h.2.1]; simp [BitVec.add_assoc]

theorem divided_values {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (divided api c s).regs.rax = c.value / 10000 ∧ (divided api c s).ms = none := by
  have values := before_divide e c
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [divided, step, Cpu.stopped, values, Cpu.readOperand, Cpu.getReg, Cpu.mdHi,
    Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get,
    Value.trunc, Size.mask, full]
  have q := quotient c.value
  change Value.divPairU .q 0#64 c.value 10000#64 = _ at q
  rw [q]
  simp [values, BitVec.udiv_def]


theorem divided_info {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (divided api c s).rip = s.rip + 29 ∧ (divided api c s).mem = (returned api c s).mem ∧
    (divided api c s).regs.rsp = s.regs.rsp - 40 := by
  have values := before_divide e c
  have full (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  simp [divided, step, Cpu.stopped, values, Cpu.readOperand, Cpu.getReg, Cpu.mdHi,
    Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get,
    Value.trunc, Size.mask, full]
  have q := quotient c.value
  change Value.divPairU .q 0#64 c.value 10000#64 = _ at q
  rw [q]
  simp [values, BitVec.add_assoc]

def released (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  let t := divided api c s
  (((t.setFlags (Flags.add .q t.regs.rsp 40 t.flags)).setReg .q .rsp
    (t.regs.rsp + 40)).setRip (s.rip + 33))

theorem release_effect {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ (divided api c s) = released api c s := by
  rw [Discv5.Bucket.X86_64.immediate_add _ .rsp 40 4 (divided_values e c).2]
  simp [released, (divided_info e c).1, BitVec.add_assoc, Regs.get]

theorem released_pc (api : Val) (c : Completion) (s : Cpu) :
    (released api c s).rip = s.rip + 33 := rfl

theorem released_sp {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (released api c s).regs.rsp = s.regs.rsp := by
  simp only [released, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.set, Value.writeView]
  rw [(divided_info e c).2.2]
  bv_decide

theorem released_rax {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (released api c s).regs.rax = c.value / 10000 := (divided_values e c).1

theorem released_live {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    (released api c s).ms = none := (divided_values e c).2

theorem released_return {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    continuation (released api c s) = continuation s := by
  unfold continuation
  rw [released_sp e c]
  apply Mem.readN_congr
  intro j fit
  change (divided api c s).mem.read _ = _
  rw [(divided_info e c).2.1]
  apply returned_frame e
  intro frame
  apply (e.frameSeparate _ frame).2.2.2
  exact Discv5.ENREndpoint.X86_64.region_offset _ e.returnValid j (by
    change j < 8 at fit
    exact fit)

def finished (api : Val) (c : Completion) (s : Cpu) : Cpu :=
  ((released api c s).setReg .q .rsp (s.regs.rsp + 8)).setRip (continuation s)

theorem ret_effect {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) (c : Completion) :
    step ⟨.ret, 1⟩ (released api c s) = finished api c s := by
  have active := released_live e c
  have target : canonical (Discv5.Bucket.X86_64.continuation (released api c s)) = true := by
    change canonical (continuation (released api c s)) = true
    rw [released_return e]
    exact e.resume.1
  rw [Discv5.Bucket.X86_64.return_effect _ active target]
  simp [finished, released_sp e c, show Discv5.Bucket.X86_64.continuation (released api c s) = continuation s from released_return e c]


theorem main_member {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off : Nat) (fits : off < image.length) :
    (text s.rip).Contains (s.rip + BitVec.ofNat 64 off) :=
  Discv5.ENREndpoint.X86_64.region_offset _ e.codeValid off fits

theorem main_running {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off : Nat) (fits : off < image.length) :
    s.rip + BitVec.ofNat 64 off ≠ continuation s := by
  intro equal
  exact e.returnOutside.1 (equal ▸ main_member e off fits)

theorem main_outside {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (off : Nat) (fits : off < image.length) :
    s.rip + BitVec.ofNat 64 off ≠ api := by
  intro equal
  exact e.apiOutside.1 (equal ▸ main_member e off fits)

theorem import_member {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s) :
    (importCode s.rip).Contains (importCode s.rip).base := by
  have h := Discv5.ENREndpoint.X86_64.region_offset _ e.importValid 0 (by decide : 0 < importImage.length)
  simpa using h

theorem returned_main_stable {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (c : Completion) : CodeStable s (returned api c s) := by
  intro a inside
  apply returned_frame e c a
  intro frame
  exact (e.frameSeparate a frame).1 inside

theorem released_main_stable {g : Grants} {api : Val} {s : Cpu} (e : Entry g api s)
    (c : Completion) : CodeStable s (released api c s) := by
  intro a inside
  change (divided api c s).mem.read a = s.mem.read a
  exact ((congrArg (fun m : Mem => m.read a) (divided_info e c).2.1)).trans (returned_main_stable e c a inside)

end Discv5.ShellNow.X86_64.Windows
