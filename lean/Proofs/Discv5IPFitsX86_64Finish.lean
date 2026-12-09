import Proofs.Discv5IPFitsX86_64Saved

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillRegister spillAddress spill_one_less immediate_add pop_effect return_effect)

set_option maxRecDepth 5000
set_option maxHeartbeats 2300000

def adjustStack (initial s : Cpu) : Cpu :=
  (((s.setFlags (Flags.add .q s.regs.rsp 40 s.flags)).setReg .q .rsp
    (s.regs.rsp + 40#64)).setRip (sitePC initial.rip 74))

def afterPop (initial s : Cpu) : Nat → Cpu
  | 0 => adjustStack initial s
  | n + 1 =>
    let current := afterPop initial s n
    let register := spillRegister (5 - n)
    { current with
      regs := { (current.regs.set register (initial.regs.get register)) with rsp := spillAddress initial (6 - (n + 1)) }
      rip := initial.rip + BitVec.ofNat 64 offsets[74 + (n + 1)]! }

theorem adjust_execution {g : Grants} {initial s : Cpu} (entry : Entry g initial) (cursor : Cursor initial 73 s) :
    Replay initial.rip (returnPC initial) s [⟨sitePC initial.rip 73, 4, none, none⟩] (adjustStack initial s) := by
  have native : step (instructionAt 73) s = adjustStack initial s := by
    rw [show instructionAt 73 = ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ from rfl,
      immediate_add _ _ _ _ cursor.live]
    change ((s.setFlags (Flags.add .q s.regs.rsp 40 s.flags)).setReg .q .rsp
      (s.regs.rsp + 40#64)).setRip (s.rip + 4#64) = _
    rw [cursor.here, next_pc _ 73 74 4 (by decide)]
    rfl
  have ran := cursor.retireAt entry native
  change Replay initial.rip (returnPC initial) s [⟨s.rip, 4, none, none⟩] (adjustStack initial s) at ran
  rwa [cursor.here] at ran

theorem afterPop_pc (initial s : Cpu) (n : Nat) :
    (afterPop initial s n).rip = initial.rip + BitVec.ofNat 64 offsets[74 + n]! := by
  cases n <;> rfl

theorem afterPop_live (initial s : Cpu) (n : Nat) : (afterPop initial s n).ms = s.ms := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem afterPop_memory (initial s : Cpu) (n : Nat) : (afterPop initial s n).mem = s.mem := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem afterPop_stack {initial s : Cpu} (cursor : Cursor initial 73 s) (n : Nat) :
    (afterPop initial s n).regs.rsp = spillAddress initial (6 - n) := by
  cases n with
  | zero =>
    change s.regs.rsp + 40#64 = initial.regs.rsp - 48#64
    rw [cursor.sp, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  | succ n => rfl

theorem afterPop_value (initial s : Cpu) (n : Nat) : (afterPop initial s n).regs.rax = s.regs.rax := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((afterPop initial s n).regs.set (spillRegister (5 - n)) _).rax = _
    unfold spillRegister
    split <;> exact ih

private theorem pop_encoding (n : Nat) (fits : n < 6) :
    instructions[74 + n]! = ⟨.pop .q (.reg (spillRegister (5 - n))), if n < 4 then 2 else 1⟩ ∧
    offsets[74 + n]! + (if n < 4 then 2 else 1) = offsets[74 + (n + 1)]! := by
  have positions : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def popEvents (initial : Cpu) : Nat → List Access
  | 0 => []
  | n + 1 => popEvents initial n ++ [⟨initial.rip + BitVec.ofNat 64 offsets[74 + n]!,
      if n < 4 then 2 else 1, some (spillAddress initial (6 - n), 8), none⟩]

theorem pop_step {g : Grants} {initial s : Cpu} (entry : Entry g initial) (cursor : Cursor initial 73 s)
    (n : Nat) (fits : n < 6) :
    Replay initial.rip (returnPC initial) (afterPop initial s n)
      [⟨initial.rip + BitVec.ofNat 64 offsets[74 + n]!,
        if n < 4 then 2 else 1, some (spillAddress initial (6 - n), 8), none⟩] (afterPop initial s (n + 1)) := by
  let i : Site := ⟨74 + n, by omega⟩
  let current := afterPop initial s n
  let r := spillRegister (5 - n)
  let len := if n < 4 then 2 else 1
  obtain ⟨op, advance⟩ := pop_encoding n fits
  have live := (afterPop_live initial s n).trans cursor.live
  have ip : current.rip = sitePC initial.rip i := afterPop_pc _ _ _
  have sp : current.regs.rsp = spillAddress initial (6 - n) := afterPop_stack cursor _
  have word : current.mem.readSize .q current.regs.rsp = initial.regs.get r := by
    rw [sp, afterPop_memory, show 6 - n = (5 - n) + 1 by omega]
    exact restored_word entry cursor.saved (by omega)
  have nextPC : current.rip + BitVec.ofNat 64 len = (afterPop initial s (n + 1)).rip := by
    rw [ip, sitePC, afterPop_pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    change initial.rip + BitVec.ofNat 64 (offsets[74 + n]! + len) = _
    rw [advance]
  have nextSP : current.regs.rsp + 8#64 = spillAddress initial (6 - (n + 1)) := by
    rw [sp, show 6 - n = (6 - (n + 1)) + 1 by omega, ← spill_one_less, BitVec.sub_add_cancel]
  have effect : step (instructionAt i) current = afterPop initial s (n + 1) := by
    change step instructions[74 + n]! current = _
    rw [op, pop_effect _ _ _ live, word, nextPC]
    change (((current.setReg .q .rsp (current.regs.rsp + 8#64)).setReg .q r
      (initial.regs.get r)).setRip (afterPop initial s (n + 1)).rip) = _
    rw [nextSP]
    have positions : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases positions with h | h | h | h | h | h <;> subst n <;> rfl
  have loaded : ImageLoaded initial.rip current.mem := (afterPop_memory initial s n).symm ▸ cursor.loaded entry
  have executed := retire_caller entry i loaded live ip effect
  change Replay initial.rip (returnPC initial) current [observe current instructions[74 + n]!]
    (afterPop initial s (n + 1)) at executed
  rw [op] at executed
  change Replay initial.rip (returnPC initial) current [⟨current.rip, len, some (current.regs.rsp, 8), none⟩] _ at executed
  rwa [sp, ip] at executed

theorem pops {g : Grants} {initial s : Cpu} (entry : Entry g initial) (cursor : Cursor initial 73 s)
    (n : Nat) (fits : n ≤ 6) :
    Replay initial.rip (returnPC initial) (adjustStack initial s) (popEvents initial n) (afterPop initial s n) := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact (ih (by omega)).append (pop_step entry cursor n (by omega))

def finishState (initial s : Cpu) : Cpu :=
  let restored := afterPop initial s 6
  (restored.setReg .q .rsp (initial.regs.rsp + 8#64)).setRip (returnPC initial)

def restoredRegisters (initial final : Cpu) : Prop :=
  ∀ i < 6, final.regs.get (spillRegister i) = initial.regs.get (spillRegister i)

theorem finish {g : Grants} {initial s : Cpu} (entry : Entry g initial) (cursor : Cursor initial 73 s) :
    ∃ trace, Replay initial.rip (returnPC initial) s trace (finishState initial s) ∧
      trace.length = 8 ∧ restoredRegisters initial (finishState initial s) ∧
      (finishState initial s).regs.rsp = initial.regs.rsp + 8#64 ∧
      (finishState initial s).regs.rax = s.regs.rax ∧ stableBytes initial (finishState initial s) ∧
      (finishState initial s).ms = none := by
  let c := afterPop initial s 6
  have position : c.rip = sitePC initial.rip 80 := afterPop_pc _ _ _
  have stackPointer : c.regs.rsp = initial.regs.rsp := by
    change spillAddress initial 0 = _
    simp [spillAddress]
  have mem := afterPop_memory initial s 6
  have live := (afterPop_live initial s 6).trans cursor.live
  have target : Discv5.Bucket.X86_64.continuation c = returnPC initial := by
    change c.mem.readSize .q c.regs.rsp = _
    rw [mem, stackPointer]
    exact caller_return_word entry cursor.memory
  have native : step (instructionAt 80) c = finishState initial s := by
    rw [show instructionAt 80 = ⟨.ret, 1⟩ from rfl,
      return_effect _ live (target.symm ▸ entry.returnCanonical), target, stackPointer]
    rfl
  have popped := pops entry cursor 6 (by decide)
  have returned := retire_caller entry 80 (mem.symm ▸ cursor.loaded entry) live position native
  refine ⟨_, (adjust_execution entry cursor).append (popped.append returned), rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases positions with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rfl
  · change (afterPop initial s 6).regs.rax = s.regs.rax
    exact afterPop_value initial s 6
  · intro a outside
    change (afterPop initial s 6).mem.read a = _
    rw [afterPop_memory]
    exact cursor.memory a outside
  · exact (afterPop_live initial s 6).trans cursor.live

end Discv5.IPFits.X86_64
