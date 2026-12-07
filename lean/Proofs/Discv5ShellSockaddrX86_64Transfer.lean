import Proofs.Discv5ShellSockaddrX86_64Scalar

namespace Discv5.ShellSockaddr.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

private def address (reg : GPR) (off : Nat) : Ea :=
  { base := some reg, disp := BitVec.ofNat 64 off }

theorem address_calc (s : Cpu) (reg : GPR) (off : Nat) (next : Address) :
    (address reg off).addr s next = s.regs.get reg + BitVec.ofNat 64 off := by
  simp [address, Ea.addr, Ea.offset]

theorem load {profile : Profile} {g : Grants} {s t : Cpu} {off : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (r : GPR) (size : Size)
    (loc len : Nat) (pointer : t.regs.rdi = input s) (fit : loc + size.bytes ≤ 32)
    (hit : At profile off ⟨.mov size (.reg r) (.mem (address .rdi loc)), len⟩) :
    let word := s.mem.readSize size (input s + BitVec.ofNat 64 loc)
    let after := putReg t r (Value.writeView size (t.regs.get r) word) (sitePC s.rip (off+len))
    Cursor profile s (off+len) after ∧
      Segment profile s.rip (continuation s) t [reading s off len loc size.bytes] after := by
  dsimp only
  have same : t.mem.readSize size (input s + BitVec.ofNat 64 loc) =
      s.mem.readSize size (input s + BitVec.ofNat 64 loc) := by
    unfold Mem.readSize
    apply readN_from
    intro i width
    exact unchanged_between cur.frame entry.inputApart _ (shift_span entry.inputValid fit i width)
  have final :
      step ⟨.mov size (.reg r) (.mem (address .rdi loc)), len⟩ t =
        putReg t r (Value.writeView size (t.regs.get r)
          (s.mem.readSize size (input s + BitVec.ofNat 64 loc))) (sitePC s.rip (off+len)) := by
    rw [step_mov_reg_mem _ _ _ cur.live rfl, address_calc,
      show t.regs.get .rdi = input s from pointer, same, cur.pc, site_add]
    rfl
  have seen : observe t ⟨.mov size (.reg r) (.mem (address .rdi loc)), len⟩ =
      reading s off len loc size.bytes := by
    change (⟨t.rip, len, some ((address .rdi loc).addr t _, size.bytes), none⟩ : Access) = _
    rw [address_calc, show t.regs.get .rdi = input s from pointer, cur.pc]
    rfl
  exact ⟨⟨rfl, cur.live, cur.frame⟩, at_step entry cur hit final seen⟩

theorem store {profile : Profile} {g : Grants} {s t : Cpu} {off : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (size : Size)
    (source : Operand) (src : (∃ r, source = .reg r) ∨ (∃ val, source = .imm val))
    (loc len : Nat) (pointer : t.regs.rdx = output s) (fit : loc + size.bytes ≤ 32)
    (hit : At profile off ⟨.mov size (.mem (address .rdx loc)) source, len⟩) :
    let word := t.readOperand size (t.rip + BitVec.ofNat 64 len) source
    let after := putMem t (t.mem.writeSize size (output s + BitVec.ofNat 64 loc) word)
      (sitePC s.rip (off+len))
    Cursor profile s (off+len) after ∧
      Segment profile s.rip (continuation s) t [writing s off len loc size.bytes] after := by
  dsimp only
  have final : step ⟨.mov size (.mem (address .rdx loc)) source, len⟩ t =
      putMem t (t.mem.writeSize size (output s + BitVec.ofNat 64 loc)
        (t.readOperand size (t.rip + BitVec.ofNat 64 len) source)) (sitePC s.rip (off+len)) := by
    rcases src with ⟨r, rfl⟩ | ⟨val, rfl⟩
    · rw [step_mov_mem_reg _ _ _ cur.live rfl, address_calc,
        show t.regs.get .rdx = output s from pointer, cur.pc, site_add]
      rfl
    · have transition : step ⟨.mov size (.mem (address .rdx loc)) (.imm val), len⟩ t =
          putMem t (t.mem.writeSize size ((address .rdx loc).addr t (t.rip + BitVec.ofNat 64 len)) (Value.trunc size val))
            (t.rip + BitVec.ofNat 64 len) := by
        simp [step, Cpu.stopped, cur.live, wellFormed2, Operand.isMem, Operand.locked, address, putMem, Cpu.setRip, Cpu.writeOperand, Cpu.writeMem, Cpu.readOperand]
      rw [transition, address_calc, show t.regs.get .rdx = output s from pointer, cur.pc, site_add]
      rfl
  have seen : observe t ⟨.mov size (.mem (address .rdx loc)) source, len⟩ =
      writing s off len loc size.bytes := by
    change (⟨t.rip, len, none, some ((address .rdx loc).addr t _, size.bytes)⟩ : Access) = _
    rw [address_calc, show t.regs.get .rdx = output s from pointer, cur.pc]
    rfl
  exact ⟨⟨rfl, cur.live, framed_write cur.frame size _ loc fit entry.outputValid⟩,
    at_step entry cur hit final seen⟩

theorem length_reg {profile : Profile} {g : Grants} {s t : Cpu} {off : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (length : Address)
    (hit : At profile off (setLength length)) :
    let after := putReg t .rax (Value.writeView .d t.regs.rax (Value.trunc .d length)) (sitePC s.rip (off+5))
    Cursor profile s (off+5) after ∧
      Segment profile s.rip (continuation s) t [plain s off 5] after := by
  dsimp only
  have final : step (setLength length) t = putReg t .rax
      (Value.writeView .d t.regs.rax (Value.trunc .d length)) (sitePC s.rip (off+5)) := by
    rw [setLength, step_mov_reg_imm _ _ _ cur.live, cur.pc, site_add]
    rfl
  exact ⟨⟨rfl, cur.live, cur.frame⟩, at_step entry cur hit final
    (congrArg (fun pc => (⟨pc, 5, none, none⟩ : Access)) cur.pc)⟩

def clearedRax (s : Cpu) (pc : Address) : Cpu :=
  let (af, u) := s.undefBit
  { u with regs := s.regs.set .rax 0, flags := Flags.logic .d 0 af s.flags, rip := pc }

theorem xor_rax {profile : Profile} {g : Grants} {s t : Cpu} {off : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (hit : At profile off zeroRax) :
    let after := clearedRax t (sitePC s.rip (off+2))
    Cursor profile s (off+2) after ∧
      Segment profile s.rip (continuation s) t [plain s off 2] after := by
  dsimp only
  have final : step zeroRax t = clearedRax t (sitePC s.rip (off+2)) := by
    unfold zeroRax
    rw [step_xor_reg_reg _ _ _ cur.live, cur.pc, site_add]
    simp [clearedRax, Cpu.undefBit, Oracle.draw, Cpu.getReg, Value.writeView, Value.trunc, BitVec.xor_self]
  exact ⟨⟨rfl, cur.live, cur.frame⟩, at_step entry cur hit final
    (congrArg (fun pc => (⟨pc, 2, none, none⟩ : Access)) cur.pc)⟩

end Discv5.ShellSockaddr.X86_64
