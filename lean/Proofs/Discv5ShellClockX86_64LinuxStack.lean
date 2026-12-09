import Proofs.Discv5ShellClockX86_64LinuxReplay
import Proofs.Discv5BucketX86_64Prologue

namespace Discv5.ShellClock.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
open Discv5.Bucket.X86_64 (spillRegister spillAddress spill_one_less spills writeN_outside push_effect)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  {s with regs := {s.regs with rsp := spillAddress s n}, mem := spills s n, rip := s.rip + BitVec.ofNat 64 offsets[n]!}

theorem slot_inside {g : Grants} {s : Cpu} (entry : Entry g s) {n j : Nat}
    (positive : 0 < n) (fit : n ≤ 11) (byte : j < 8) :
    (frame s.regs.rsp).Contains (spillAddress s n + BitVec.ofNat 64 j) := by
  have bound := s.regs.rsp.isLt
  have enough := entry.stackRoom
  have ptrNat : (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
    have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]
  have baseNat : (frame s.regs.rsp).base.toNat = s.regs.rsp.toNat - 88 := by
    exact BitVec.toNat_sub_of_le enough
  change (frame s.regs.rsp).base.toNat ≤ (spillAddress s n + BitVec.ofNat 64 j).toNat ∧
    (spillAddress s n + BitVec.ofNat 64 j).toNat < (frame s.regs.rsp).base.toNat + 88
  rw [baseNat, BitVec.toNat_add, ptrNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem spills_outside {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (fit : n ≤ 6)
    {p : Address} (outside : ¬(frame s.regs.rsp).Contains p) : (spills s n).read p = s.mem.read p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j hj equal
    exact outside (equal ▸ slot_inside entry (by omega : 0 < n + 1) (by omega : n + 1 ≤ 11) hj)

theorem afterPush_stable {g : Grants} {s : Cpu} (entry : Entry g s) (n : Nat) (fit : n ≤ 6) :
    CodeStable s (afterPush s n) := by
  intro a code
  apply spills_outside entry n fit
  intro stack
  exact (entry.codeApart _ (by simp)).1 a code stack

def prologueEvent (s : Cpu) (n : Nat) : Observation :=
  ⟨s.rip + BitVec.ofNat 64 offsets[n]!, if n < 2 then 1 else 2, none, some (spillAddress s (n + 1), 8), none⟩

def prologueTrace (s : Cpu) : Nat → List Observation
  | 0 => []
  | n + 1 => prologueTrace s n ++ [prologueEvent s n]

private theorem prologue_inst (n : Nat) (fit : n < 6) :
    instruction ⟨n, by omega⟩ = .user ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    offsets[n]! + (if n < 2 then 1 else 2) = offsets[n + 1]! := by
  have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> rfl

theorem push_step {g : Grants} {s : Cpu} (entry : Entry g s) (r : RandomCompletion) (n : Nat) (fit : n < 6) :
    Replay r s.rip (continuation s) (output s) (afterPush s n) [prologueEvent s n] (afterPush s (n + 1)) := by
  let i : Slot := ⟨n, by omega⟩
  have live : (afterPush s n).ms = none := entry.live
  obtain ⟨instruction, offset⟩ := prologue_inst n fit
  have readReg : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have executed : step ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ (afterPush s n) = afterPush s (n + 1) := by
    rw [push_effect _ _ _ live, readReg]
    have nextPC : (afterPush s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        (afterPush s (n + 1)).rip := by
      change s.rip + BitVec.ofNat 64 offsets[n]! + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        s.rip + BitVec.ofNat 64 offsets[n + 1]!
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rw [nextPC]
    change { (afterPush s n) with
      regs := { (afterPush s n).regs with rsp := spillAddress s n - 8#64 },
      mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
      rip := (afterPush s (n + 1)).rip } = _
    rw [spill_one_less]
    rfl
  have fetched := userStep entry r i _ instruction live (afterPush_stable entry n (by omega)) rfl executed
  change Replay r s.rip (continuation s) (output s) (afterPush s n) [observe (afterPush s n) i] (afterPush s (n + 1)) at fetched
  have notRead : ¬ 23 ≤ i.val := by dsimp [i]; omega
  have writes : i.val < 6 ∨ i = callSlot := Or.inl (by dsimp [i]; omega)
  simp only [observe, notRead, if_false, writes, if_true] at fetched
  have w : width i = if n < 2 then 1 else 2 := by
    have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [w] at fetched
  change Replay r s.rip (continuation s) (output s) (afterPush s n)
    [⟨(afterPush s n).rip, if n < 2 then 1 else 2, none, some (spillAddress s n - 8#64, 8), none⟩] (afterPush s (n + 1)) at fetched
  rw [spill_one_less] at fetched
  exact fetched

theorem pushes {g : Grants} {s : Cpu} (entry : Entry g s) (r : RandomCompletion) (n : Nat) (fit : n ≤ 6) :
    Replay r s.rip (continuation s) (output s) s (prologueTrace s n) (afterPush s n) := by
  induction n with
  | zero =>
    have same : afterPush s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [same]
    exact .done _
  | succ n ih => exact (ih (by omega)).append (push_step entry r n (by omega))

end Discv5.ShellClock.X86_64.Linux
