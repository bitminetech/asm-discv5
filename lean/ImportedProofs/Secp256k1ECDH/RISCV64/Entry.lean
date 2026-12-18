import ImportedProofs.Secp256k1ECDH.RISCV64.Dispatch
import Proofs.HMACSHA256.RISCV64Frame
import Proofs.P256ModPow.RISCVControl

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_write reg_zero reg_advance pc_put pc_write memory_write)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 12000

private def save (slot : FrameSlot) : Op :=
  scalar (.store .double slot.register 2 (BitVec.ofNat 64 (288 + 8 * slot.index))) 2

def restore (slot : FrameSlot) : Op :=
  scalar (.load .double slot.register 2 (BitVec.ofNat 64 (288 + 8 * slot.index))) 2

def enterFrame : List Op := scalar (.addi 2 2 (-400#64)) 2 :: frameSlots.map save
def leaveFrame : List Op :=
  frameSlots.map restore ++ [scalar (.addi 2 2 400#64) 2, scalar .ret 2]

open Secp256k1PublicKey.RISCV64 (decodeChunk)

theorem frame_code_matches :
    (instructions.take 14).mapM decodeChunk = some (enterFrame.map Secp256k1PublicKey.RISCV64.Op.core) ∧
      (instructions.drop (instructions.length - 15)).mapM decodeChunk = some (leaveFrame.map Secp256k1PublicKey.RISCV64.Op.core) ∧
      byteLength (instructions.take 14) = 28 ∧
      byteLength (instructions.take (instructions.length - 15)) = 0x2ec := by
  decide +kernel

private def spills (slots : List FrameSlot) (s : CPU) :=
  run (slots.map save) s

private theorem spilled (s : CPU) (slot : FrameSlot) :
    (save slot).step s = (s.advance 2).write
      (s.mem.write64 (s.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) (s.reg slot.register)) := rfl

private theorem spills_reg (slots : List FrameSlot) (s : CPU) (r : Reg) :
    (spills slots s).reg r = s.reg r := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    change (spills rest ((save slot).step s)).reg r = _
    rw [ih, spilled, reg_write, reg_advance]

private theorem spills_pc (slots : List FrameSlot) (s : CPU) :
    (spills slots s).pc = s.pc + BitVec.ofNat 64 (2 * slots.length) := by
  induction slots generalizing s with
  | nil => exact (BitVec.add_zero _).symm
  | cons slot rest ih =>
    change (spills rest ((save slot).step s)).pc = _
    rw [ih, spilled, pc_write]
    change s.pc + 2#64 + BitVec.ofNat 64 (2 * rest.length) = _
    simp only [List.length_cons, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    rw [BitVec.add_comm (2#64)]

private theorem spills_memory (s : CPU) (n : Nat) (bound : n ≤ 13) :
    (spills ((List.range n).map frameSlot) s).mem =
      writeWords s.mem (s.reg 2 + 288#64) (fun i => s.reg (frameSlot i).register) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have next : (frameSlot n).index = n := frameSlot_index ⟨n, by omega⟩
    have step : spills ((List.range (n + 1)).map frameSlot) s =
        (save (frameSlot n)).step (spills ((List.range n).map frameSlot) s) := by
      simp only [spills, List.range_succ, List.map_append, run, List.foldl_append, List.map_cons,
        List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [step, spilled, memory_write, spills_reg _ s 2, spills_reg _ s (frameSlot n).register, next, ih (by omega)]
    simp only [writeWords, BitVec.ofNat_add, BitVec.add_assoc]

def savedBase (s : CPU) : Addr := s.reg 2 - 112#64

private def savedMemory (s : CPU) :=
  writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

structure Entered (s t : CPU) : Prop where
  pc : t.pc = s.pc + 28#64
  stack : t.reg 2 = s.reg 2 - 400#64
  memory : t.mem = savedMemory s
  registers : ∀ r, r ≠ 2 → t.reg r = s.reg r

private def reserve (s : CPU) : CPU := (s.advance 2).put 2 (s.reg 2 - 400#64)

private theorem reserve_step (s : CPU) : (scalar (.addi 2 2 (-400#64)) 2).step s = reserve s := by
  change (s.advance 2).put 2 (s.reg 2 + (-400#64)) = _
  unfold reserve
  rw [BitVec.sub_eq_add_neg]

private theorem run_cons (op : Op) (tail : List Op) (s : CPU) :
    run (op :: tail) s = run tail (op.step s) := rfl

attribute [local irreducible] Crypto.P256.ModPow.RISCV64.run

private theorem enter_run (s : CPU) : run enterFrame s = spills frameSlots (reserve s) := by
  rw [enterFrame, run_cons, reserve_step]
  rfl

attribute [local irreducible] spills

set_option maxHeartbeats 4000000 in
theorem enter_effect (s : CPU) : Entered s (run enterFrame s) := by
  rw [enter_run]
  generalize held : reserve s = reserved
  have sp : reserved.reg 2 = s.reg 2 - 400#64 := by rw [← held, reserve, reg_put]; rfl
  have register (r : Reg) (other : r ≠ 2) : reserved.reg r = s.reg r := by
    rw [← held, reserve, reg_put, if_neg other, reg_advance]
    split
    · rename_i zero
      rw [zero, reg_zero]
    · rfl
  have saved : ∀ i : Fin 13, (frameSlot i.val).register ≠ 2 := by decide +kernel
  have slots : frameSlots = (List.range 13).map frameSlot := by decide +kernel
  constructor
  · rw [spills_pc, ← held, reserve, pc_put]
    change s.pc + 2#64 + 26#64 = s.pc + 28#64
    rw [BitVec.add_assoc]; rfl
  · exact (spills_reg frameSlots reserved 2).trans sp
  · rw [slots, spills_memory _ _ (by decide), sp, show reserved.mem = s.mem from held ▸ (rfl : (reserve s).mem = s.mem), savedMemory, savedBase,
      show s.reg 2 - 400#64 + 288#64 = s.reg 2 - 112#64 by bv_omega]
    have regs (i : Nat) : i < 13 → reserved.reg (frameSlot i).register = s.reg (frameSlot i).register :=
      fun inside => register _ (saved ⟨i, inside⟩)
    generalize s.mem = mem
    generalize s.reg 2 - 112#64 = base
    have words (n : Nat) (bound : n ≤ 13) :
        writeWords mem base (fun i => reserved.reg (frameSlot i).register) n =
          writeWords mem base (fun i => s.reg (frameSlot i).register) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [writeWords, writeWords, ih (by omega), regs n (by omega)]
    exact words 13 (by decide)
  · intro r other
    exact (spills_reg frameSlots reserved r).trans (register r other)

theorem Entered.saved {s t : CPU} (entry : Entered s t) (i : Fin 13) :
    t.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  rw [entry.memory, savedMemory, writeWords_word _ _ _ 13 i.val i.isLt (by decide)]

theorem Entered.outside {s t : CPU} (entry : Entered s t) (p : Addr)
    (separation : 104 ≤ (p - savedBase s).toNat) : t.mem.cells p = s.mem.cells p := by
  rw [entry.memory, savedMemory]
  exact writeWords_outside _ _ _ 13 _ separation

end Discv5.Imported.Secp256k1ECDH.RISCV64
