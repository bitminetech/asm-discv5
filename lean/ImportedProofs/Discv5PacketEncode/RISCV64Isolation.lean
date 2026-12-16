import ImportedProofs.Discv5PacketEncode.RISCV64Ciphers

namespace Discv5.PacketEncode.RISCV64

open Crypto.RISCV64 hiding Op
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op CtrScheduledRun CtrSailRun)
open Crypto.AES128GCMAE.RISCV64 (SailPath)
open AES128GHASH.RV64 (GhashOp ScheduledSail)
open Crypto.ARM64.Imported (address_reconstruct cells_write8_outside write32_cells_outside write64_cells_outside)

set_option maxRecDepth 18000
set_option maxHeartbeats 1500000

private theorem preserve_store (w : Width) (m : Memory) (a p v : Addr)
    (clear : ¬(memoryEvent (.write a w)).writes p) :
    (w.store m a v).cells p = m.cells p := by
  have apart : w.bytes ≤ (p-a).toNat :=
    Nat.le_of_not_gt (fun h => clear ⟨_, h, (address_reconstruct a p).symm⟩)
  cases w with
  | byte =>
    apply cells_write8_outside
    intro same
    subst p
    simp [Width.bytes] at apart
  | word => exact write32_cells_outside _ _ _ _ apart
  | double => exact write64_cells_outside _ _ _ _ apart

private theorem aes_step (op : Op) (s : CPU) (p : Addr)
    (outside : ∀ a ∈ op.accesses s, ¬(memoryEvent a).writes p) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | core op =>
    cases op with
    | core op =>
      cases op with
      | core op =>
        cases op with
        | scalar instr =>
          rcases instr with ⟨inst, n⟩
          cases inst <;> try rfl
          case store w r base imm =>
            exact preserve_store w s.mem (s.reg base + imm) p (s.reg r)
              (outside _ (List.mem_cons_of_mem _ List.mem_cons_self))
          case branch =>
            change ((Instruction.step _ s).mem.cells p) = _
            simp only [Instruction.step]
            split <;> rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | branchNonnegative =>
    simp only [Op.step]
    split <;> rfl
  | _ => rfl

private theorem hash_step (op : GhashOp) (s : CPU) (p : Addr)
    (outside : ∀ a ∈ op.accesses s, ¬(memoryEvent a).writes p) :
    (op.step s).mem.cells p = s.mem.cells p := by
  cases op with
  | aes inner => exact aes_step inner s p outside
  | mask => rfl

variable {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {events : List (List Access)} {first final : Machine}
    {ops : List GhashOp}

theorem mask_frame (run : CtrScheduledRun base env tick s events out)
    (p : Addr) (stable : ∀ i t, (env.advance i t).cells p = t.mem.cells p)
    (outside : ∀ e ∈ events, ∀ a ∈ e, ¬(memoryEvent a).writes p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick s out r op tail _ _ _ ih =>
    have head := aes_step op (s.write (env.advance tick s)) p (outside _ List.mem_cons_self)
    exact (ih (fun e h => outside e (.tail _ h))).trans (head.trans (stable tick s))

private theorem aes_frame (run : CtrSailRun env tick first s events final out)
    (p : Addr) (stable : ∀ i t, (env.advance i t).cells p = t.mem.cells p)
    (outside : ∀ e ∈ events, ∀ a ∈ e, ¬(memoryEvent a).writes p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @cons tick m next final s out op ast tail _ _ _ _ ih =>
    have head := aes_step op (s.write (env.advance tick s)) p (outside _ List.mem_cons_self)
    exact (ih (fun e h => outside e (.tail _ h))).trans (head.trans (stable tick s))

private theorem hash_frame (run : ScheduledSail env tick first s ops events final out)
    (p : Addr) (stable : ∀ i t, (env.advance i t).cells p = t.mem.cells p)
    (outside : ∀ e ∈ events, ∀ a ∈ e, ¬(memoryEvent a).writes p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step tick m next final s out op rest tail ast _ _ _ ih =>
    have head := hash_step op (s.write (env.advance tick s)) p (outside _ List.mem_cons_self)
    exact (ih (fun e h => outside e (.tail _ h))).trans (head.trans (stable tick s))

theorem seal_frame (run : SailPath env tick first s events final out)
    (p : Addr) (stable : ∀ i t, (env.advance i t).cells p = t.mem.cells p)
    (outside : ∀ e ∈ events, ∀ a ∈ e, ¬(memoryEvent a).writes p) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | done => rfl
  | aes earlier _ ih =>
    exact (ih (fun e h => outside e (List.mem_append_right _ h))).trans
      (aes_frame earlier p stable (fun e h => outside e (List.mem_append_left _ h)))
  | hash earlier _ ih =>
    exact (ih (fun e h => outside e (List.mem_append_right _ h))).trans
      (hash_frame earlier p stable (fun e h => outside e (List.mem_append_left _ h)))

end Discv5.PacketEncode.RISCV64
