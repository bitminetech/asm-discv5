import ImportedProofs.Secp256k1PointAffine.RISCV64.Replay

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Memory Width Access BorrowAgreement)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.ARM64.Imported (read8_write8)

def SameOctets (left right : Memory) : Prop :=
  ∀ p, left.read8 p = right.read8 p

theorem SameOctets.read32 {left right : Memory} (same : SameOctets left right) (p : Addr) :
    left.read32 p = right.read32 p := by
  unfold SameOctets at same
  simp only [Arm64.Memory.read32, same]

theorem SameOctets.read64 {left right : Memory} (same : SameOctets left right) (p : Addr) :
    left.read64 p = right.read64 p := by
  unfold SameOctets at same
  simp only [Arm64.Memory.read64, same]

theorem SameOctets.load {left right : Memory} (same : SameOctets left right) (w : Width) (p : Addr) :
    w.load left p = w.load right p := by
  cases w
  · simp only [Crypto.RISCV64.Width.load, same p]
  · simp only [Crypto.RISCV64.Width.load, same.read32]
  · simp only [Crypto.RISCV64.Width.load, same.read64]

private theorem SameOctets.write8 {left right : Memory} (same : SameOctets left right)
    (p : Addr) (value : BitVec 8) : SameOctets (left.write8 p value) (right.write8 p value) := by
  intro q
  simp only [read8_write8, same q]

theorem SameOctets.store {left right : Memory} (same : SameOctets left right) (w : Width) (p value : Addr) :
    SameOctets (w.store left p value) (w.store right p value) := by
  cases w <;> simp only [Crypto.RISCV64.Width.store, Arm64.Memory.write32, Arm64.Memory.write64]
  all_goals repeat' apply SameOctets.write8
  all_goals exact same

structure OctetAgreement (s t : CPU) : Prop where
  pc : s.pc = t.pc
  registers : s.regs = t.regs
  memory : SameOctets s.mem t.mem

private theorem OctetAgreement.overlay {s t : CPU} (h : OctetAgreement s t) :
    t = s.write t.mem := by
  cases s
  cases t
  exact congrArg₂ (fun pc regs => CPU.mk pc regs _) h.pc.symm h.registers.symm

theorem OctetAgreement.accesses {s t : CPU} (same : OctetAgreement s t) (op : Op) :
    op.accesses s = op.accesses t :=
  op.accesses_agree (P := fun _ => False) ⟨same.pc, same.registers, fun _ bad => bad.elim⟩

private theorem instruction_octets {s t : CPU} (instr : Crypto.RISCV64.Instruction)
    (agree : OctetAgreement s t) : OctetAgreement (instr.step s) (instr.step t) := by
  rw [agree.overlay]
  rcases instr with ⟨op, size⟩
  cases op
  case load w d base off =>
    change OctetAgreement ((s.advance size).put d (w.load s.mem (s.reg base + off)))
      (((s.write t.mem).advance size).put d (w.load t.mem (s.reg base + off)))
    rw [agree.memory.load w]
    exact ⟨rfl, rfl, agree.memory⟩
  case store w r base off =>
    exact ⟨rfl, rfl, agree.memory.store w _ _⟩
  case branch b x y off =>
    simp only [Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_write]
    split <;> exact ⟨rfl, rfl, agree.memory⟩
  all_goals exact ⟨rfl, rfl, agree.memory⟩

theorem OctetAgreement.step {s t : CPU} (agree : OctetAgreement s t) (op : Op) :
    OctetAgreement (op.step s) (op.step t) := by
  rw [agree.overlay]
  cases op with
  | shiftRight => exact ⟨rfl, rfl, agree.memory⟩
  | core aes =>
    cases aes with
    | loadUnsignedWord d b off =>
      simp only [Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.RISCV64.reg_write,
        agree.memory.read32]
      exact ⟨rfl, rfl, agree.memory⟩
    | setIfZero | xorImmediate => exact ⟨rfl, rfl, agree.memory⟩
    | branchNonnegative =>
      simp only [Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.RISCV64.reg_write]
      split <;> exact ⟨rfl, rfl, agree.memory⟩
    | core poly =>
      cases poly with
      | mul | sltu => exact ⟨rfl, rfl, agree.memory⟩
      | core chacha =>
        cases chacha with
        | addImmediateWord => exact ⟨rfl, rfl, agree.memory⟩
        | core hmac =>
          cases hmac with
          | scalar instr => exact instruction_octets instr ⟨rfl, rfl, agree.memory⟩
          | sub | lui | jal => exact ⟨rfl, rfl, agree.memory⟩

end Discv5.Imported.Secp256k1PointAffine.RISCV64
