import ImportedProofs.Discv5ChallengeNew.RISCV64.ProtocolSetup

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

private theorem read_write_byte (mem : Memory) (a b : Addr) (v : Byte) :
    (mem.write8 a v).read8 b = if b = a then v else mem.read8 b := by
  unfold Arm64.Memory.read8 Arm64.Memory.write8
  by_cases h : b = a <;> simp [h]

theorem cell_ne {s : CPU} (fit : (slot s).Valid) {i j : Nat} (a : i < 136) (b : j < 136) (ne : i ≠ j) :
    cell s i ≠ cell s j := by
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [cell_nat fit a, cell_nat fit b] at h
  omega

theorem fixed_write (entry : Entry layout ordinary p linked s initial)
    (cursor : current.reg 10 = cell s 94) :
    SlotWrite s current (execBlock nonceBlock current) 94 3 ∧
    BytesAt (execBlock nonceBlock current).mem (cell s 94) [0#8, 1#8, 1#8] := by
  have mem : (execBlock nonceBlock current).mem =
      ((current.mem.write8 (cell s 94) 0#8).write8 (cell s 95) 1#8).write8 (cell s 96) 1#8 := by
    rw [execBlock, nonce_instructions, nonce_writes, cursor]
    rw [show cell s 94 + 1#64 = cell s 95 from cell_at s 94 1,
      show cell s 94 + 2#64 = cell s 96 from cell_at s 94 2]
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro a outside
    have avoid (i : Nat) (lo : 94 ≤ i) (hi : i < 97) : a ≠ cell s i := by
      intro eq
      apply outside
      rw [eq, part_contains entry.slotFits (by decide) (by omega)]
      exact ⟨lo, hi⟩
    rw [mem, read_write_byte, if_neg (avoid 96 (by decide) (by decide)), read_write_byte,
      if_neg (avoid 95 (by decide) (by decide)), read_write_byte, if_neg (avoid 94 (by decide) (by decide))]
  · intro i hi
    change i < 3 at hi
    rw [mem, cell_at]
    have h1 : cell s 94 ≠ cell s 95 := cell_ne entry.slotFits (by decide) (by decide) (by decide)
    have h2 : cell s 94 ≠ cell s 96 := cell_ne entry.slotFits (by decide) (by decide) (by decide)
    have h3 : cell s 95 ≠ cell s 96 := cell_ne entry.slotFits (by decide) (by decide) (by decide)
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
      simp only [Nat.reduceAdd, read_write_byte, if_neg h1, if_neg h2, if_neg h3, if_true] <;> rfl

theorem size_write (entry : Entry layout ordinary p linked s initial)
    (cursor : current.reg 10 = cell s 109) :
    SlotWrite s current (execBlock idNonceBlock current) 109 2 ∧
    BytesAt (execBlock idNonceBlock current).mem (cell s 109) [0#8, 24#8] := by
  have mem : (execBlock idNonceBlock current).mem =
      (current.mem.write8 (cell s 109) 0#8).write8 (cell s 110) 24#8 := by
    rw [execBlock, idNonce_instructions, size_writes, cursor,
      show cell s 109 + 1#64 = cell s 110 from cell_at s 109 1]
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro a outside
    have avoid (i : Nat) (lo : 109 ≤ i) (hi : i < 111) : a ≠ cell s i := by
      intro eq
      apply outside
      rw [eq, part_contains entry.slotFits (by decide) (by omega)]
      exact ⟨lo, hi⟩
    rw [mem, read_write_byte, if_neg (avoid 110 (by decide) (by decide)), read_write_byte,
      if_neg (avoid 109 (by decide) (by decide))]
  · intro i hi
    change i < 2 at hi
    rw [mem, cell_at]
    have ne : cell s 109 ≠ cell s 110 := cell_ne entry.slotFits (by decide) (by decide) (by decide)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      simp only [Nat.reduceAdd, read_write_byte, if_neg ne, if_true] <;> rfl

end Discv5.ChallengeNew.RISCV64
