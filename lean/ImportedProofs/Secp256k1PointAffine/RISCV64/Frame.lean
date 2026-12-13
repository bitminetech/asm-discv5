import ImportedProofs.Secp256k1PointAffine.RISCV64.Transport

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Memory Width Access)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.ARM64.Imported (address_reconstruct cells_write8_outside write32_cells_outside write64_cells_outside)

def Writes (p : Addr) : Access → Prop
  | .write a w => (p - a).toNat < w.bytes
  | _ => False

private theorem store_outside (w : Width) (m : Memory) (a p v : Addr)
    (apart : w.bytes ≤ (p - a).toNat) : (w.store m a v).cells p = m.cells p := by
  cases w with
  | byte =>
    apply cells_write8_outside
    intro same
    subst p
    simp [Width.bytes] at apart
  | word => exact write32_cells_outside _ _ _ _ apart
  | double => exact write64_cells_outside _ _ _ _ apart

private theorem instruction_frame (instr : Crypto.RISCV64.Instruction) (s : CPU) (p : Addr)
    (outside : ∀ a ∈ instr.observations s, ¬Writes p a) : (instr.step s).mem.cells p = s.mem.cells p := by
  rcases instr with ⟨op, size⟩
  cases op
  case store w r base off =>
    apply store_outside
    exact Nat.le_of_not_gt (outside (.write (s.reg base + off) w)
      (by simp [Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses]))
  case branch =>
    simp only [Crypto.RISCV64.Instruction.step]
    split <;> rfl
  all_goals rfl

theorem op_frame (op : Op) (s : CPU) (p : Addr)
    (outside : ∀ a ∈ op.accesses s, ¬Writes p a) : (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | shiftRight => rfl
  | core aes =>
    cases aes with
    | loadUnsignedWord | setIfZero | xorImmediate => rfl
    | branchNonnegative =>
      simp only [Op.step, Crypto.AES128CTR.RISCV64.Op.step]
      split <;> rfl
    | core poly =>
      cases poly with
      | mul | sltu => rfl
      | core chacha =>
        cases chacha with
        | addImmediateWord => rfl
        | core hmac =>
          cases hmac with
          | scalar instr => exact instruction_frame instr s p outside
          | sub | lui | jal => rfl

theorem replay_frame {Label : Type} {images : Images Label} {s out : CPU}
    {events : List (List Access)} (path : Replay images s events out) (p : Addr)
    (outside : ∀ step ∈ events, ∀ a ∈ step, ¬Writes p a) :
    out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step s t label op events _ _ _ ih =>
    exact (ih fun e h => outside e (List.mem_cons_of_mem _ h)).trans
      (op_frame op s p (outside _ List.mem_cons_self))

end Discv5.Imported.Secp256k1PointAffine.RISCV64
