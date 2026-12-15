import Proofs.Discv5ShellReceiveMacOSX86Fetch
import Proofs.Discv5ShellReceiveMacOSX86SelectBits
import Models.Discv5ActionX86_64
import Std.Tactic.BVDecide

namespace Discv5.ShellReceive.MacOS.X86_64
open X86
open Discv5.Action.X86_64 (Access)

/-- Register-indexed memory bit instructions name an entire 32-bit fdset
word. The retiring bit update in the CPU model writes one byte of that word. -/
def bitWordAddress (s : Cpu) (ea : Ea) (index : GPR) (next : Val) : Val :=
  ea.addr s next + ((Value.sext .d (s.getReg .d index false)).sshiftRight 5 <<< (2 : Nat))

def observe (s : Cpu) (ins : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 ins.len
  match ins.op with
  | .bin .cmp size (.reg _) (.mem ea) | .bin .cmp size (.mem ea) (.imm _)
  | .cmov _ size _ (.mem ea) | .mov size (.reg _) (.mem ea)
  | .movx _ _ size _ (.mem ea) =>
    ⟨s.rip, ins.len, some (ea.addr s next, size.bytes), none⟩
  | .mov size (.mem ea) _ =>
    ⟨s.rip, ins.len, none, some (ea.addr s next, size.bytes)⟩
  | .call (.indirect (.mem ea)) =>
    ⟨s.rip, ins.len, some (ea.addr s next, 8), some (s.regs.rsp - 8, 8)⟩
  | .push .. | .call .. => ⟨s.rip, ins.len, none, some (s.regs.rsp - 8, 8)⟩
  | .pop .. | .ret => ⟨s.rip, ins.len, some (s.regs.rsp, 8), none⟩
  | .jmp (.indirect (.mem ea)) => ⟨s.rip, ins.len, some (ea.addr s next, 8), none⟩
  | .bit .bts .d (.mem ea) (.reg index) =>
    let word := bitWordAddress s ea index next
    ⟨s.rip, ins.len, some (word, 4), some (word, 4)⟩
  | .bit .bt .d (.mem ea) (.reg index) =>
    ⟨s.rip, ins.len, some (bitWordAddress s ea index next, 4), none⟩
  | .repstrop .rep .stos .b =>
    ⟨s.rip, ins.len, none, if s.regs.rcx = 0 then none else some (s.regs.rdi, 1)⟩
  | _ => ⟨s.rip, ins.len, none, none⟩

inductive Segment (base stop : Val) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Segment base stop s [] s
  | ordinary {s t finish : Cpu} {trace : List Access} (i : Slot)
      (live : s.ms = none) (running : s.rip ≠ stop) (pc : s.rip = pcAt base i)
      (decoded : decodeReceive (fetch s (instruction i).len) = some (instruction i))
      (retired : step (instruction i) s = t) (tail : Segment base stop t trace finish) :
      Segment base stop s (observe s (instruction i) :: trace) finish

theorem Segment.append {base stop : Val} {s t u : Cpu} {front suffix : List Access}
    (before : Segment base stop s front t) (after : Segment base stop t suffix u) :
    Segment base stop s (front ++ suffix) u := by
  induction before with
  | done => exact after
  | ordinary slot live running pc fetched retired _ next =>
    exact .ordinary slot live running pc fetched retired (next after)

theorem actual_step {base stop : Val} {s : Cpu}
    (live : s.ms = none) (running : s.rip ≠ stop)
    (image : loaded s.mem base linkedBody) (i : Slot) (pc : s.rip = pcAt base i) :
    Segment base stop s [observe s (instruction i)] (step (instruction i) s) :=
  .ordinary i live running pc (fetched_instruction image i pc) rfl (.done _)

theorem descriptor_addresses (s : Cpu) (nonnegative : s.regs.rcx.getLsbD 31 = false) :
    let fd := (Value.trunc .d s.regs.rcx).toNat
    byteAddress s = s.regs.rax + BitVec.ofNat 64 (fd / 8) ∧
    bitWordAddress s bitsetBase .rcx (s.rip + 3) =
      s.regs.rax + BitVec.ofNat 64 (4 * (fd / 32)) := by
  have shift5 (r : Val) (nonnegative : r.getLsbD 31 = false) :
      (Value.sext .d (Value.trunc .d r)).sshiftRight 5 = (Value.trunc .d r).ushiftRight 5 :=
    descriptor_shift_by r nonnegative 5
  have divisor (r : Val) (n : Nat) :
      r.ushiftRight n = BitVec.ofNat 64 (r.toNat / 2^n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) r.isLt)).symm
  have word (r : Val) : (((r.ushiftRight 5) <<< (2 : Nat)) : Val) =
      BitVec.ofNat 64 (4 * (r.toNat / 32)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    rw [Nat.shiftLeft_eq]
    simp [Nat.mul_comm]
  simp only [byteAddress, bitStringByte, bitWordAddress, bitsetBase, Ea.addr, Ea.offset, Cpu.getReg,
    Regs.get, Bool.false_eq_true, if_false]
  rw [descriptor_shift _ nonnegative, shift5 _ nonnegative, divisor _ 3, word]
  generalize (Value.trunc .d s.regs.rcx).toNat = fd
  change s.regs.rax + 0#64 + 0#64 + BitVec.ofNat 64 (fd / 8) =
    s.regs.rax + BitVec.ofNat 64 (fd / 8) ∧
    s.regs.rax + 0#64 + 0#64 + BitVec.ofNat 64 (4 * (fd / 32)) =
      s.regs.rax + BitVec.ofNat 64 (4 * (fd / 32))
  simp only [BitVec.add_zero, and_self]

theorem descriptor_byte_in_word (fd : Nat) :
    4 * (fd / 32) ≤ fd / 8 ∧ fd / 8 < 4 * (fd / 32) + 4 := by omega

end Discv5.ShellReceive.MacOS.X86_64
