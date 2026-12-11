import ImportedProofs.Discv5RandomRISCV64.Payload

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (read64_write64 read64_write64_apart write64_keeps_slot)

set_option maxRecDepth 1000000
set_option maxHeartbeats 9000000

def payloadSlots : List Nat := [112,120,128,136,144,152,160,168]

def slotValue (s : CPU) (o : Nat) : Addr :=
  if o = 112 then 64 else if o = 120 then 24 else if o = 128 then 40 else goldWord s (o - 136)

abbrev putSlot (s : CPU) (mem : Memory) (o : Nat) : Memory :=
  mem.write64 (s.reg 2 + BitVec.ofNat 64 o) (slotValue s o)

theorem state_write_preserves_stack (s : CPU) (apart : scratchApart s) (m : Memory)
    (i : Nat) (stackFit : i + 8 ≤ 208) (v : Addr) :
    (m.write64 (s.reg 9 + 144#64) v).read64 (s.reg 2 + BitVec.ofNat 64 i) =
      m.read64 (s.reg 2 + BitVec.ofNat 64 i) := by
  apply read64_write64_apart
  intro a b eq
  change s.reg 2 + BitVec.ofNat 64 i + BitVec.ofNat 64 a.val =
    s.reg 9 + BitVec.ofNat 64 (112 + 32) + BitVec.ofNat 64 b.val at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add,Nat.add_assoc] at eq
  have := a.isLt
  have := b.isLt
  exact apart _ (by omega) _ (by omega) eq

theorem stage_table (linked : LinkedImage) (s : CPU) (apart : scratchApart s) :
    (staged linked s).mem = (payloadSlots.foldl (putSlot s) s.mem).write64
      (s.reg 9 + 144#64) (goldWord s 32 + 1) := by
  rw [stage_memory linked s apart]
  have setup : (afterHeader s).mem = (run headerOps s).mem := rfl
  rw [setup,header_memory]
  rfl

theorem other_slots (s : CPU) (m : Memory) (o : Nat) (writes : List Nat)
    (apart : ∀ w ∈ writes, (o + 8 ≤ w ∨ w + 8 ≤ o) ∧ o + 8 < 2^64 ∧ w + 8 < 2^64) :
    (writes.foldl (putSlot s) m).read64 (s.reg 2 + BitVec.ofNat 64 o) =
      m.read64 (s.reg 2 + BitVec.ofNat 64 o) := by
  induction writes generalizing m with
  | nil => rfl
  | cons w tail ih =>
    rw [List.foldl_cons,ih _ (fun v h => apart v (List.mem_cons_of_mem _ h))]
    have ⟨separation,bounds⟩ := apart w List.mem_cons_self
    exact write64_keeps_slot _ _ _ _ _ separation bounds

theorem folded_slots (s : CPU) (m : Memory) (o : Nat) (writes : List Nat)
    (inside : o ∈ writes)
    (legal : ∀ a ∈ writes, a ∈ payloadSlots)
    (unique : writes.Nodup) :
    (writes.foldl (putSlot s) m).read64 (s.reg 2 + BitVec.ofNat 64 o) = slotValue s o := by
  have pairwise : ∀ a ∈ payloadSlots, ∀ b ∈ payloadSlots, a ≠ b →
      (a + 8 ≤ b ∨ b + 8 ≤ a) ∧ a + 8 < 2^64 ∧ b + 8 < 2^64 := by decide +kernel
  induction writes generalizing m with
  | nil => simp at inside
  | cons w tail ih =>
    rw [List.foldl_cons]
    have suffixUnique := (List.nodup_cons.mp unique).2
    rcases List.mem_cons.mp inside with h | h
    · subst w
      rw [other_slots s _ _ tail (fun v later =>
        pairwise o (legal o List.mem_cons_self) v (legal v (List.mem_cons_of_mem _ later))
          (fun same => (List.nodup_cons.mp unique).1 (same ▸ later)))]
      exact read64_write64 _ _ _
    · exact ih _ h (fun v hv => legal v (List.mem_cons_of_mem _ hv)) suffixUnique

theorem payload_slot (linked : LinkedImage) (s : CPU) (apart : scratchApart s)
    (o : Nat) (inside : o ∈ payloadSlots) :
    (staged linked s).mem.read64 (s.reg 2 + BitVec.ofNat 64 o) = slotValue s o := by
  have fits : ∀ x ∈ payloadSlots, x + 8 ≤ 208 := by decide +kernel
  rw [stage_table linked s apart,state_write_preserves_stack s apart _ o (fits o inside)]
  exact folded_slots s _ o payloadSlots inside (fun _ h => h) (by decide +kernel)

theorem saved_slot_preserved (linked : LinkedImage) (s : CPU) (apart : scratchApart s)
    (o : Nat) (inside : o + 8 ≤ 104) :
    (staged linked s).mem.read64 (s.reg 2 + BitVec.ofNat 64 o) =
      s.mem.read64 (s.reg 2 + BitVec.ofNat 64 o) := by
  have range : ∀ w ∈ payloadSlots, 112 ≤ w ∧ w + 8 < 2^64 := by decide +kernel
  rw [stage_table linked s apart,state_write_preserves_stack s apart _ o (by omega)]
  exact other_slots s s.mem o payloadSlots (fun w h => ⟨.inl (by have := (range w h).1; omega),
    by omega,(range w h).2⟩)

end Discv5.Random.RISCV64
