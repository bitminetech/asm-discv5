import Proofs.Discv5ShellCloseX86_64MacOSMemory

namespace Discv5.ShellClose.X86_64.MacOS
open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less spills push_effect immediate_sub)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5500
set_option maxHeartbeats 3000000

def wrap (n : Nat) (fits : n < 23 := by decide) : Site := .wrapper ⟨n,fits⟩

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  {s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 mainOffsets[n]!}

def prologueEvent (s : Cpu) (n : Nat) : Observation :=
  ⟨s.rip + BitVec.ofNat 64 mainOffsets[n]!, if n < 2 then 1 else 2, [], [(spillAddress s (n+1),8)], none⟩

def prologueTrace (s : Cpu) : Nat → List Observation
  | 0 => []
  | n+1 => prologueTrace s n ++ [prologueEvent s n]

private theorem pushOpcode (n : Nat) (fits : n < 6) :
    (wrap n (by omega)).opcode = ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    mainOffsets[n]! + (if n < 2 then 1 else 2) = mainOffsets[n+1]! := by
  have possible : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem pushes {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : Cpu} (entry : Entry g loader owned table s) (n : Nat) (fit : n ≤ 6) :
    Prefix s.rip (continuation s) loader regs c s (prologueTrace s n) (afterPush s n) := by
  induction n with
  | zero =>
    have unchanged : afterPush s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      rw [BitVec.add_zero]
    rw [unchanged]
    exact .empty _
  | succ n ih =>
    have fits : n < 6 := by omega
    let site := wrap n (by omega)
    obtain ⟨inst,delta⟩ := pushOpcode n fits
    have atPC : (afterPush s n).rip = site.address s.rip := rfl
    have live : (afterPush s n).ms = none := entry.live
    have value : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
      have possible : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have effect : step site.opcode (afterPush s n) = afterPush s (n+1) := by
      rw [show site.opcode = _ from inst, push_effect _ _ _ live, value]
      have next : (afterPush s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
          (afterPush s (n+1)).rip := by
        change s.rip + BitVec.ofNat 64 mainOffsets[n]! + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
          s.rip + BitVec.ofNat 64 mainOffsets[n+1]!
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, delta]
      rw [next]
      change { (afterPush s n) with
        regs := {(afterPush s n).regs with rsp := spillAddress s n - 8#64}
        mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n))
        rip := (afterPush s (n+1)).rip } = _
      rw [spill_one_less]
      rfl
    have executed := executeSite (regs := regs) (c := c) entry site live
      (stable_all entry (spillsWrites entry n (by omega))) atPC effect
    rw [show site.opcode = _ from inst] at executed
    have event : observe (afterPush s n) (⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ : Instr) =
        prologueEvent s n := by
      change (⟨_, _, _, [(spillAddress s n - 8#64,8)], _⟩ : Observation) = _
      rw [spill_one_less]
      rfl
    rw [event] at executed
    exact (ih (by omega)).append executed

def aligned (s : Cpu) : Cpu :=
  let u := afterPush s 6
  {u with
    regs := {u.regs with rsp := spillAddress s 7}
    flags := Flags.sub .q (spillAddress s 6) 8 u.flags
    rip := s.rip + 14}

theorem alignStack {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : Cpu} (entry : Entry g loader owned table s) :
    Prefix s.rip (continuation s) loader regs c (afterPush s 6)
      [observe (afterPush s 6) (wrap 6).opcode] (aligned s) := by
  apply executeSite (u := afterPush s 6) entry (wrap 6) entry.live (stable_all entry (spillsWrites entry 6 (by decide))) rfl
  have effect := immediate_sub (afterPush s 6) .rsp 8 4 entry.live
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ (afterPush s 6) = _
  rw [effect]
  change { (afterPush s 6) with
    regs := {(afterPush s 6).regs with rsp := spillAddress s 6 - 8#64}
    flags := Flags.sub .q (spillAddress s 6) 8 (afterPush s 6).flags
    rip := s.rip + 10 + 4 } = _
  rw [spill_one_less, BitVec.add_assoc]
  rfl

end Discv5.ShellClose.X86_64.MacOS
