import Proofs.Discv5CandidateFindRISCV64Execute

noncomputable section

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view patchWord savedGpr run_store_word)
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.StoreBE.RISCV64 (patchRAM)

def saveIndex (i : Nat) : BitVec 5 :=
  ([1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List (BitVec 5))[i]!

def snapshot (s : Machine) (i : Nat) : Address := (savedGpr s i).getD 0

def slotAddress (s : Machine) (i : Nat) : Address :=
  (stack s).base + BitVec.ofNat 64 (8 * i)

theorem stack_nat {place : Placement} {s : Machine} {base : Address} (entry : Entry place s base) :
    (stack s).base.toNat = (stackPointer s).toNat - 112 :=
  BitVec.toNat_sub_of_le entry.stackLower

theorem stack_valid {place : Placement} {s : Machine} {base : Address} (entry : Entry place s base) :
    (stack s).Valid := by
  change (stack s).base.toNat + 112 ≤ 2 ^ 64
  rw [stack_nat entry]
  have bound := (stackPointer s).isLt
  have low := entry.stackLower
  omega

theorem spill_slot {place : Placement} {s : Machine} {base : Address} (entry : Entry place s base)
    (i : Nat) (fit : i < 13) : Span (stack s) (slotAddress s i) 8 ∧ (slotAddress s i).toNat % 8 = 0 := by
  have valid := stack_valid entry
  change (stack s).base.toNat + 112 ≤ 2^64 at valid
  constructor
  · intro j hj
    change (stack s).Contains ((stack s).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i + j < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show (stack s).base.toNat + (8 * i + j) < 2 ^ 64 by omega)]
    change (stack s).base.toNat ≤ (stack s).base.toNat + (8 * i + j) ∧
      (stack s).base.toNat + (8 * i + j) < (stack s).base.toNat + 112
    omega
  · simp only [slotAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 8 * i < 2^64 by omega),
      Nat.mod_eq_of_lt (show (stack s).base.toNat + 8 * i < 2^64 by omega), stack_nat entry]
    have align := entry.stackAligned
    have low := entry.stackLower
    omega

def spillMemory (place : Placement) (s : Machine) : Nat → Machine
  | 0 => s
  | n + 1 => patchWord (spillMemory place s n) (place.physical (slotAddress s n)) (snapshot s n)

def allocation (s : Machine) (base : Address) : Machine :=
  put (put (put s .nextPC (base + 2#64)) .x2 (stack s).base) .PC (base + 2#64)

def slotPC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (2 + 2 * n)

def pushState (place : Placement) (s : Machine) (base : Address) : Nat → Machine
  | 0 => allocation s base
  | n + 1 =>
    let following := slotPC base (n + 1)
    let before := put (pushState place s base n) .nextPC following
    let stored := patchWord before (place.physical (slotAddress s n)) (snapshot s n)
    put stored .PC following

theorem spill_frame {place : Placement} {s : Machine} {base : Address}
    (entry : Entry place s base) (n : Nat) (fit : n ≤ 13) : Frame place s (spillMemory place s n) := by
  induction n with
  | zero => exact .refl place s
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    exact (ih (by omega)).patch entry span aligned

theorem prologue_frame {place : Placement} {s : Machine} {base : Address}
    (entry : Entry place s base) (n : Nat) (fit : n ≤ 13) : Frame place s (pushState place s base n) := by
  induction n with
  | zero =>
    exact (((Frame.refl place s).put .nextPC _ (by decide)).put .x2 _ (by decide)).put .PC _ (by decide)
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    exact (((ih (by omega)).put .nextPC _ (by decide)).patch entry span aligned).put .PC _ (by decide)


def siteAt (i : Fin 48) : Site := sites[i.val]'(by exact i.isLt)

theorem site_mem (i : Fin 48) : siteAt i ∈ sites := List.getElem_mem i.isLt

theorem allocate_stack {place : Placement} {s : Machine} {base : Address} (entry : Entry place s base) :
    Replay base (link s) s [.caller (observed s base (siteAt 0))] (allocation s base) := by
  let next := put s .nextPC (base + 2#64)
  have sr : next.regs.get? .x2 = some (stackPointer s) :=
    (read_put_other _ _ _ _ (by decide)).trans entry.stackReg
  have readSP : (rX_bits (.Regidx 2#5)).run next = .ok (stackPointer s) next := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 (stackPointer s) sr]
  have effect : (executeScalar (.ITYPE (-112, .Regidx 2, .Regidx 2, .ADDI))).run next =
      .ok (.Retire_Success ()) (put next .x2 (stack s).base) := by
    apply add_immediate _ _ _ _ readSP
    change (wX_bits (.Regidx 2) (stackPointer s + (-112#64))).run next = _
    rw [← BitVec.sub_eq_add_neg]
    rfl
  have nextPC : (put next .x2 (stack s).base).regs.get? .nextPC = some (base + 2#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt 0).offset) := by
    change s.regs.get? .PC = some (base + 0#64)
    rw [BitVec.add_zero]
    exact entry.pc
  have execute : (executeScalar (siteAt 0).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 0).offset +
        BitVec.ofNat 64 (siteAt 0).encoding.width)) =
      .ok (.Retire_Success ()) (put next .x2 (stack s).base) := by
    change (executeScalar (.ITYPE (-112, .Regidx 2, .Regidx 2, .ADDI))).run
      (put s .nextPC (base + 0#64 + 2#64)) = _
    rw [BitVec.add_zero]
    exact effect
  have step := retire_at entry (Frame.refl place s) (site_mem 0) pc execute nextPC
  change Replay base (link s) s [.caller (observed s (base + 0#64) (siteAt 0))] (allocation s base) at step
  rwa [BitVec.add_zero] at step

end Discv5.CandidateFind.RISCV64
