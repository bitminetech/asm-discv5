import Proofs.Discv5ShellSendX86_64LinuxMemory

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (spillRegister spillAddress spill_one_less spills push_effect)

set_option maxRecDepth 4000

def afterPush (s : Cpu) (n : Nat) : Cpu :=
  {s with
    regs := {s.regs with rsp := spillAddress s n}
    mem := spills s n
    rip := s.rip + BitVec.ofNat 64 linuxOffsets[n]!}

def pushEvent (s : Cpu) (n : Nat) : Observation :=
  .ordinary ⟨s.rip + BitVec.ofNat 64 linuxOffsets[n]!, if n < 2 then 1 else 2,
    none, some (spillAddress s (n + 1), 8)⟩

def pushTrace (s : Cpu) : Nat → List Observation
  | 0 => []
  | n + 1 => pushTrace s n ++ [pushEvent s n]

private theorem push_decode (n : Nat) (fit : n < 6) :
    archiveInstruction (⟨n, by change n < 46; omega⟩ : Site) =
      .user ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ ∧
    linuxOffsets[n]! + (if n < 2 then 1 else 2) = linuxOffsets[n+1]! := by
  have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> rfl

theorem push_frame {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (n : Nat) (fit : n ≤ 6) : Frame s (afterPush s n) :=
  spill_frame e n fit

theorem push_step {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (c : SendCompletion) (n : Nat) (fit : n < 6) :
    Replay c s.rip (continuation s) (afterPush s n) [pushEvent s n] [] (afterPush s (n + 1)) := by
  let i : Site := ⟨n, by change n < 46; omega⟩
  have live : (afterPush s n).ms = none := e.live
  obtain ⟨insn, offset⟩ := push_decode n fit
  have readReg : (afterPush s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases which with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have retired : step ⟨.push .q (.reg (spillRegister n)), if n < 2 then 1 else 2⟩ (afterPush s n) =
      afterPush s (n + 1) := by
    rw [push_effect _ _ _ live, readReg]
    have nextPC : (afterPush s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        (afterPush s (n + 1)).rip := by
      change s.rip + BitVec.ofNat 64 linuxOffsets[n]! + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        s.rip + BitVec.ofNat 64 linuxOffsets[n+1]!
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rw [nextPC]
    change { (afterPush s n) with
      regs := { (afterPush s n).regs with rsp := spillAddress s n - 8#64 },
      mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
      rip := (afterPush s (n + 1)).rip } = _
    rw [spill_one_less]
    rfl
  have run := userStep e c i _ insn live (push_frame e n (by omega)) rfl retired
  change Replay c s.rip (continuation s) (afterPush s n)
    [.ordinary ⟨(afterPush s n).rip, if n < 2 then 1 else 2, none,
      some ((afterPush s n).regs.rsp - 8#64, 8)⟩] [] (afterPush s (n + 1)) at run
  simpa only [pushEvent, afterPush, spill_one_less] using run

theorem pushes {g : Grants} {table socket action s} (e : Entry g table socket action s)
    (c : SendCompletion) (n : Nat) (fit : n ≤ 6) :
    Replay c s.rip (continuation s) s (pushTrace s n) [] (afterPush s n) := by
  induction n with
  | zero =>
    have eq : afterPush s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [eq]
    exact .done _
  | succ n ih =>
    exact (ih (by omega)).append (push_step e c n (by omega))

end Discv5.ShellSend.X86_64.Linux
