import ImportedProofs.Secp256k1LiftX.X86_64.Code

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

private def tagAddress : Ea := { base := some .rbp }
private def deltaAddress : Ea := { base := some .r12, disp := -2#64 }
private def readTag : Instr := ⟨.movx .zero .d .b .r12 (.mem tagAddress), 5⟩
private def subtractTwo : Instr := ⟨.lea .d .rcx deltaAddress, 5⟩
private def compareTag : Instr := ⟨.bin .cmp .d (.reg .rcx) (.imm 1#64), 3⟩
private def branchTag : Instr := ⟨.jcc .a 0x1fe#64, 6⟩

def tagCode : List Instr := [readTag, subtractTwo, compareTag, branchTag]

theorem tag_code_matches : ((instructions.drop 11).take 4).mapM decodeChunk = some tagCode := by
  decide +kernel

abbrev recognizedTag (tag : BitVec 8) : Prop := tag = 2#8 ∨ tag = 3#8

theorem byte_size (m : Mem) (a : Val) : m.readSize .b a = (m.read a).zeroExtend 64 := by
  simp [Mem.readSize, Size.bytes, Mem.readN]

private theorem load_tag (s : Cpu) (live : s.ms = none) :
    step readTag s = { s with
      regs := s.regs.set .r12 (s.mem.readSize .b (s.regs.get .rbp))
      rip := s.rip + 5#64 } := by
  simp [readTag, tagAddress, step, Cpu.stopped, live, Op.lockIllegal, Op.anyLocked,
    Operand.locked, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.setReg, Cpu.setRip,
    Value.writeView, Value.trunc]
  congr 1
  rw [byte_size]
  have checked : ∀ b : BitVec 8, Value.zext .b (b.zeroExtend 64) &&& Size.d.mask =
      b.zeroExtend 64 := by decide +kernel
  exact checked _

private theorem tag_test (tag : BitVec 8) (flags : Flags) :
    Cc.a.eval (Flags.sub .d
      ((tag.zeroExtend 64 + 18446744073709551614#64) &&& Size.d.mask &&& Size.d.mask)
      (1#64 &&& Size.d.mask) flags) = !decide (recognizedTag tag) := by
  have checked : ∀ t : BitVec 8, Cc.a.eval (Flags.sub .d
      ((t.zeroExtend 64 + 18446744073709551614#64) &&& Size.d.mask &&& Size.d.mask)
      (1#64 &&& Size.d.mask) default) =
      !decide (recognizedTag t) := by decide +kernel
  exact checked tag

set_option maxHeartbeats 2500000 in
theorem tag_dispatch (s : Cpu) (live : s.ms = none)
    (destination : canonical (s.rip + 529#64) = true) :
    let tag := (s.mem.readSize .b (s.regs.get .rbp)).setWidth 8
    let out := execute tagCode s
    out.rip = s.rip + (if recognizedTag tag then 19#64 else 529#64) ∧
      out.regs.get .r12 = tag.zeroExtend 64 ∧ out.regs.get .rax = s.regs.get .rax ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [tagCode, execute, List.foldl_cons, List.foldl_nil]
  rw [load_tag s live]
  simp only [subtractTwo, compareTag, branchTag]
  rw [step_lea (len := 5) .d .rcx deltaAddress (by exact live) rfl,
    step_cmp_reg_imm (len := 3) .d .rcx 1#64 (by exact live)]
  have next : s.rip + 5#64 + 5#64 + 3#64 + 6#64 + 0x1fe#64 = s.rip + 529#64 := by bv_omega
  rw [step_jcc (len := 6) .a 0x1fe#64 (by exact live) (fun _ => by rwa [next])]
  simp [deltaAddress, Ea.offset, Cpu.getReg, Regs.get_set_same, Regs.get_set_ne, Value.writeView,
    Value.trunc, live, BitVec.add_assoc]
  let raw := s.mem.readSize .b (s.regs.get .rbp)
  have octet : raw = (raw.setWidth 8).zeroExtend 64 := by
    dsimp only [raw]
    rw [byte_size]
    have checked : ∀ b : BitVec 8, b.zeroExtend 64 = ((b.zeroExtend 64).setWidth 8).zeroExtend 64 :=
      by decide +kernel
    exact checked _
  refine ⟨?_, octet⟩
  have gate : Cc.a.eval (Flags.sub .d
      ((raw + 18446744073709551614#64) &&& Size.d.mask &&& Size.d.mask)
      (1#64 &&& Size.d.mask) s.flags) = !decide (recognizedTag (raw.setWidth 8)) := by
    conv_lhs => rw [octet]
    exact tag_test (raw.setWidth 8) s.flags
  change (if Cc.a.eval (Flags.sub .d
    ((raw + 18446744073709551614#64) &&& Size.d.mask &&& Size.d.mask)
    (1#64 &&& Size.d.mask) s.flags) then s.rip + 529#64 else s.rip + 19#64) = _
  rw [gate]
  by_cases valid : recognizedTag (raw.setWidth 8) <;> simp [valid, raw]

theorem tag_frame_registers (s : Cpu) (live : s.ms = none)
    (destination : canonical (s.rip + 529#64) = true) :
    let t := execute tagCode s
    t.regs.get .rbp = s.regs.get .rbp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
      t.regs.get .r15 = s.regs.get .r15 := by
  simp only [tagCode, execute, List.foldl_cons, List.foldl_nil]
  rw [load_tag s live]
  simp only [subtractTwo, compareTag, branchTag]
  rw [step_lea (len := 5) .d .rcx deltaAddress (by exact live) rfl,
    step_cmp_reg_imm (len := 3) .d .rcx 1#64 (by exact live)]
  have next : s.rip + 5#64 + 5#64 + 3#64 + 6#64 + 0x1fe#64 = s.rip + 529#64 := by bv_omega
  rw [step_jcc (len := 6) .a 0x1fe#64 (by exact live) (fun _ => by rwa [next])]
  simp [Regs.get_set_ne]
