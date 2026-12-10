import Proofs.Discv5ShellClockX86_64WindowsReplay
import Proofs.Discv5BucketX86_64Prologue

namespace Discv5.ShellClock.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants)
open Discv5.Bucket.X86_64 (spillRegister spillAddress spill_one_less spills writeN_outside push_effect)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  {s with regs := {s.regs with rsp := spillAddress s n}, mem := spills s n, rip := s.rip + BitVec.ofNat 64 offsets[n]!}

theorem slot_inside {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) {n j : Nat}
    (positive : 0 < n) (fit : n ≤ 12) (byte : j < 8) :
    (frame s.regs.rsp).Contains (spillAddress s n + BitVec.ofNat 64 j) := by
  have bound := s.regs.rsp.isLt
  have enough := entry.stackRoom
  have ptrNat : (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
    have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]
  have baseNat : (frame s.regs.rsp).base.toNat = s.regs.rsp.toNat - 96 := by
    apply BitVec.toNat_sub_of_le
    change 96 ≤ s.regs.rsp.toNat
    omega
  change (frame s.regs.rsp).base.toNat ≤ (spillAddress s n + BitVec.ofNat 64 j).toNat ∧
    (spillAddress s n + BitVec.ofNat 64 j).toNat < (frame s.regs.rsp).base.toNat + 96
  rw [baseNat, BitVec.toNat_add, ptrNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem spills_outside {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) (n : Nat) (fit : n ≤ 6)
    {p : Address} (outside : ¬(frame s.regs.rsp).Contains p) : (spills s n).read p = s.mem.read p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j hj equal
    exact outside (equal ▸ slot_inside entry (by omega : 0 < n + 1) (by omega : n + 1 ≤ 12) hj)

theorem afterPush_stable {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) (n : Nat) (fit : n ≤ 6) :
    CodeStable s (afterPush s n) := by
  intro a code
  apply spills_outside entry n fit
  intro stack
  exact (entry.stable _ (by simp) _ (by simp)) a code stack


def prologueEvent (s : Cpu) (n : Nat) : Observation :=
  ⟨s.rip + BitVec.ofNat 64 offsets[n]!, if n < 2 then 1 else 2, none, some (spillAddress s (n + 1), 8), none⟩

def prologueTrace (s : Cpu) : Nat → List Observation
  | 0 => []
  | n + 1 => prologueTrace s n ++ [prologueEvent s n]

private theorem prologue_inst (n : Nat) (fit : n < 6) :
    instruction ⟨n, by omega⟩ = ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    offsets[n]! + (if n < 2 then 1 else 2) = offsets[n + 1]! := by
  have isOne : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases isOne with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> rfl

theorem push_step {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) (r : RandomCompletion) (n : Nat) (fit : n < 6) :
    Replay r rngAPI s.rip (childBase s.rip) (output s) (afterPush s n) [prologueEvent s n] (afterPush s (n + 1)) := by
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
  change Windows.instruction i = ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ at instruction
  have atPC : (afterPush s n).rip = pcAt s.rip i := rfl
  obtain ⟨running, outside⟩ := slot_guards entry i atPC (child_outside_text entry)
  have fetched := userStep (t := afterPush s (n + 1)) entry r i live running outside (afterPush_stable entry n (by omega)) atPC (by simpa [instruction] using executed)
  rw [instruction] at fetched
  simp only [observe] at fetched
  change Replay r rngAPI s.rip (childBase s.rip) (output s) (afterPush s n)
    [⟨(afterPush s n).rip, if n < 2 then 1 else 2, none, some (spillAddress s n - 8#64, 8), none⟩] (afterPush s (n + 1)) at fetched
  rw [spill_one_less] at fetched
  exact fetched

theorem pushes {g : Grants} {clockAPI rngAPI : Val} {s : Cpu} (entry : Entry g clockAPI rngAPI s) (r : RandomCompletion) (n : Nat) (fit : n ≤ 6) :
    Replay r rngAPI s.rip (childBase s.rip) (output s) s (prologueTrace s n) (afterPush s n) := by
  induction n with
  | zero =>
    have same : afterPush s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [same]
    exact .done _
  | succ n ih => exact (ih (by omega)).append (push_step entry r n (by omega))

end Discv5.ShellClock.X86_64.Windows
