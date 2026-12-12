import Proofs.Discv5ShellCloseX86_64WindowsMemory

namespace Discv5.ShellClose.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellClose.Windows (Context)
open Discv5.ShellClose.X86_64.MacOS (Writes)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spill_one_less spills push_effect immediate_sub)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5500
set_option maxHeartbeats 3000000

def wrap (n : Nat) (fits : n < chunks.length := by decide) : Site := .wrapper ⟨n,fits⟩

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  {s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 offsets[n]!}

def prologueEvent (s : Cpu) (n : Nat) : Observation :=
  ⟨s.rip + BitVec.ofNat 64 offsets[n]!, if n < 2 then 1 else 2, none, some (spillAddress s (n+1),8), [], none⟩

def prologueTrace (s : Cpu) : Nat → List Observation
  | 0 => []
  | n+1 => prologueTrace s n ++ [prologueEvent s n]

private theorem pushOpcode (n : Nat) (fits : n < 6) :
    (wrap n (by change n < 36; omega)).instruction = ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    offsets[n]! + (if n < 2 then 1 else 2) = offsets[n+1]! := by
  have possible : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

theorem pushes {g : Grants} {targets : ImportTargets} {c : Context}
    {replies : Replies} {s : Cpu} (entry : Entry g targets c s) (n : Nat) (fit : n ≤ 6) :
    CertifiedReplay s targets replies s (prologueTrace s n) [] (afterPush s n) := by
  induction n with
  | zero =>
    have unchanged : afterPush s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      rw [BitVec.add_zero]
    rw [unchanged]
    exact .nil _
  | succ n ih =>
    have fits : n < 6 := by omega
    let site := wrap n (by change n < 36; omega)
    obtain ⟨inst,delta⟩ := pushOpcode n fits
    have atPC : (afterPush s n).rip = site.pc s.rip := rfl
    have live : (afterPush s n).ms = none := entry.live
    have value : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
      have possible : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases possible with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have effect : step site.instruction (afterPush s n) = afterPush s (n+1) := by
      rw [show site.instruction = _ from inst, push_effect _ _ _ live, value]
      have next : (afterPush s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
          (afterPush s (n+1)).rip := by
        change s.rip + BitVec.ofNat 64 offsets[n]! + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
          s.rip + BitVec.ofNat 64 offsets[n+1]!
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, delta]
      rw [next]
      change { (afterPush s n) with
        regs := {(afterPush s n).regs with rsp := spillAddress s n - 8#64}
        mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n))
        rip := (afterPush s (n+1)).rip } = _
      rw [spill_one_less]
      rfl
    have executed := executeSite (replies := replies) entry (spillsWrites entry n (by omega)) site atPC live effect
    rw [show site.instruction = _ from inst] at executed
    have event : observe (afterPush s n) (⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ : Instr) =
        prologueEvent s n := by
      change (⟨_, _, none, some (spillAddress s n - 8#64,8), [], none⟩ : Observation) = _
      rw [spill_one_less]
      rfl
    rw [event] at executed
    exact (ih (by omega)).append executed

def aligned (s : Cpu) : Cpu :=
  let u := afterPush s 6
  {u with
    regs := {u.regs with rsp := spillAddress s 11}
    flags := Flags.sub .q (spillAddress s 6) 40 u.flags
    rip := s.rip + 14}

theorem alignStack {g : Grants} {targets : ImportTargets} {c : Context}
    {replies : Replies} {s : Cpu} (entry : Entry g targets c s) :
    CertifiedReplay s targets replies (afterPush s 6)
      [observe (afterPush s 6) (wrap 6).instruction] [] (aligned s) := by
  apply executeSite (u := afterPush s 6) entry (spillsWrites entry 6 (by decide)) (wrap 6) rfl entry.live
  have effect := immediate_sub (afterPush s 6) .rsp 40 4 entry.live
  change step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ (afterPush s 6) = _
  rw [effect]
  change { (afterPush s 6) with
    regs := {(afterPush s 6).regs with rsp := spillAddress s 6 - 40#64}
    flags := Flags.sub .q (spillAddress s 6) 40 (afterPush s 6).flags
    rip := s.rip + 10 + 4 } = _
  have eq : spillAddress s 6 - 40#64 = spillAddress s 11 := by unfold spillAddress; bv_omega
  rw [eq, BitVec.add_assoc]
  rfl

end Discv5.ShellClose.X86_64.Windows
