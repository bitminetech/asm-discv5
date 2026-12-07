import Proofs.Discv5LookupDistancesX86_64Call

namespace Discv5.LookupDistances.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillRegister spillAddress spills spill_one_less offset_in writeN_outside
  read_word_unchanged read_write_word immediate_add pop_effect return_effect)

private theorem slot_nat {a : Authority} {s : Cpu} (entry : Entry a s) {n : Nat} (bound : n ≤ 8) :
    (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
  have enough := entry.stackLower
  have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]

private theorem read_other_slot {a : Authority} {s : Cpu} (entry : Entry a s) (memory : Mem)
    (value : Val) {i k : Nat} (one : 0 < i) (two : 0 < k)
    (first : i ≤ 8) (second : k ≤ 8) (distinct : i ≠ k) :
    (memory.writeSize .q (spillAddress s k) value).readSize .q (spillAddress s i) =
      memory.readSize .q (spillAddress s i) := by
  apply read_word_unchanged
  intro j hj
  apply writeN_outside
  intro q hq eq
  change q < 8 at hq
  have h := congrArg BitVec.toNat eq
  have natI := slot_nat entry first
  have natK := slot_nat entry second
  have stackFits := s.regs.rsp.isLt
  have stackLower := entry.stackLower
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    natI, natK, Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (show q < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * i + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * k + q < 2^64 by omega)] at h
  omega

private theorem saved_word {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (room : n ≤ 6)
    {i : Nat} (used : i < n) :
    (spills s n).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases newest : i = n
    · subst i
      exact read_write_word _ _ _
    · rw [read_other_slot entry _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)

theorem saved_before_return {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat} (used : i < 6) :
    (callMemory s).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  unfold callMemory
  rw [read_other_slot entry _ _ (by omega) (by decide) (by omega) (by decide) (by omega)]
  exact saved_word entry 6 (by decide) used

theorem caller_return_word {a : Authority} {s : Cpu} (entry : Entry a s) :
    (callMemory s).readSize .q s.regs.rsp = continuation s := by
  apply read_word_unchanged
  intro i within
  apply call_memory_outside entry
  intro stackHit
  exact (entry.stackSeparate _ stackHit).2.2.2.2 (offset_in entry.returnSlotValid within)

structure BeforeRestore (initial current : Cpu) : Prop where
  rip : current.rip = initial.rip + 112#64
  sp : current.regs.rsp = spillAddress initial 7
  running : current.ms = none
  memory : current.mem = callMemory initial

def opened (s t : Cpu) : Cpu :=
  { t with
    regs := {t.regs with rsp := spillAddress s 6}
    flags := Flags.add .q t.regs.rsp 8 t.flags
    rip := s.rip + 116#64 }

def afterPop (s t : Cpu) : Nat → Cpu
  | 0 => opened s t
  | n + 1 =>
    let old := afterPop s t n
    let r := spillRegister (5 - n)
    { old with
      regs := (old.regs.set .rsp (spillAddress s (5 - n))).set r (s.regs.get r)
      rip := s.rip + BitVec.ofNat 64 offsets[38 + n]! }

def popEvent (s : Cpu) (n : Nat) : Access :=
  ⟨s.rip + BitVec.ofNat 64 offsets[37 + n]!, some (spillAddress s (6 - n), 8), none⟩

def popTrace (s : Cpu) : Nat → List Access
  | 0 => []
  | n + 1 => popTrace s n ++ [popEvent s n]

private theorem pop_instruction (n : Nat) (fit : n < 6) :
    instructions[37 + n]! = ⟨.pop .q (.reg (spillRegister (5 - n))), if n < 4 then 2 else 1⟩ ∧
    offsets[37 + n]! + (if n < 4 then 2 else 1) = offsets[38 + n]! := by
  have index : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 5000 in
theorem adjust {a : Authority} {s t : Cpu} (entry : Entry a s) (post : BeforeRestore s t) :
    Replay s.rip (continuation s) t [⟨s.rip + 112#64, none, none⟩] (opened s t) := by
  have loaded : ImageLoaded s.rip t.mem := by
    rw [post.memory]
    exact caller_image_after entry (fun _ => call_memory_outside entry)
  have executed : step instructions[36]! t = opened s t := by
    change step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ t = _
    rw [immediate_add t .rsp 8 4 post.running]
    have sp : t.regs.rsp + 8#64 = spillAddress s 6 := by
      rw [post.sp, ← spill_one_less s 6, BitVec.sub_add_cancel]
    change { t with
      regs := {t.regs with rsp := t.regs.rsp + 8#64}
      flags := Flags.add .q t.regs.rsp 8 t.flags
      rip := t.rip + 4#64 } = _
    rw [sp, post.rip, BitVec.add_assoc]
    rfl
  have retired := retire_at (u := t) entry 36 loaded post.running post.rip executed
  change Replay s.rip (continuation s) t [⟨t.rip, none, none⟩] (opened s t) at retired
  rwa [post.rip] at retired

theorem pop_fields {s t : Cpu} (post : BeforeRestore s t) {n : Nat} (fit : n ≤ 6) :
    (afterPop s t n).regs.rsp = spillAddress s (6 - n) ∧ (afterPop s t n).mem = callMemory s ∧
    (afterPop s t n).ms = none ∧ (afterPop s t n).rip = s.rip + BitVec.ofNat 64 offsets[37 + n]! := by
  induction n with
  | zero => exact ⟨rfl, post.memory, post.running, rfl⟩
  | succ n prev =>
    have fields := prev (by omega)
    refine ⟨?_, fields.2.1, fields.2.2.1, ?_⟩
    · have next : 6 - (n + 1) = 5 - n := by omega
      rw [next]
      have index : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases index with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · change s.rip + BitVec.ofNat 64 offsets[38 + n]! = s.rip + BitVec.ofNat 64 offsets[37 + (n + 1)]!
      rw [show 38 + n = 37 + (n + 1) by omega]

set_option maxRecDepth 5000 in
theorem pop_step {a : Authority} {s t : Cpu} (entry : Entry a s) (post : BeforeRestore s t)
    (n : Nat) (fit : n < 6) :
    Replay s.rip (continuation s) (afterPop s t n) [popEvent s n] (afterPop s t (n + 1)) := by
  let i : Fin 44 := ⟨37 + n, by omega⟩
  let u := afterPop s t n
  obtain ⟨sp, mem, running, pc⟩ := pop_fields post (n := n) (by omega)
  have loaded : ImageLoaded s.rip u.mem := by
    change ImageLoaded s.rip (afterPop s t n).mem
    rw [mem]
    exact caller_image_after entry (fun _ => call_memory_outside entry)
  obtain ⟨instruction, offset⟩ := pop_instruction n fit
  have nextSp : u.regs.rsp + 8#64 = spillAddress s (5 - n) := by
    change (afterPop s t n).regs.rsp + 8#64 = _
    rw [sp, ← show 5 - n + 1 = 6 - n by omega, ← spill_one_less, BitVec.sub_add_cancel]
  have readValue : u.mem.readSize .q u.regs.rsp = s.regs.get (spillRegister (5 - n)) := by
    change (afterPop s t n).mem.readSize .q (afterPop s t n).regs.rsp = _
    rw [mem, sp, ← show 5 - n + 1 = 6 - n by omega]
    exact saved_before_return entry (by omega)
  have stepped : step instructions[i.val]! u = afterPop s t (n + 1) := by
    change step instructions[37 + n]! u = _
    rw [instruction, pop_effect u _ _ running, readValue, nextSp]
    have nextPc : u.rip + BitVec.ofNat 64 (if n < 4 then 2 else 1) = (afterPop s t (n + 1)).rip := by
      change (afterPop s t n).rip + BitVec.ofNat 64 (if n < 4 then 2 else 1) = s.rip + BitVec.ofNat 64 offsets[38 + n]!
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, offset]
    rw [nextPc]
    rfl
  have retired := retire_at (u := u) entry i loaded running pc stepped
  change Replay s.rip (continuation s) u [observe u instructions[37 + n]!] _ at retired
  rw [instruction] at retired
  change Replay s.rip (continuation s) u [⟨(afterPop s t n).rip, some ((afterPop s t n).regs.rsp, 8), none⟩]
    (afterPop s t (n + 1)) at retired
  rwa [sp, pc] at retired

theorem pops {a : Authority} {s t : Cpu} (entry : Entry a s) (post : BeforeRestore s t)
    (n : Nat) (fit : n ≤ 6) : Replay s.rip (continuation s) (opened s t) (popTrace s n) (afterPop s t n) := by
  induction n with
  | zero => exact .done _
  | succ n prev => exact (prev (by omega)).append (pop_step entry post n (by omega))

def returnedFrom (s popped : Cpu) : Cpu :=
  { popped with regs := popped.regs.set .rsp (s.regs.rsp + 8#64), rip := continuation s }

def returned (s t : Cpu) : Cpu := returnedFrom s (afterPop s t 6)

theorem returned_pc (s t : Cpu) : (returned s t).rip = continuation s := rfl

theorem returned_rsp (s t : Cpu) : (returned s t).regs.rsp = s.regs.rsp + 8#64 := rfl

theorem returned_frame_data {s t : Cpu} (post : BeforeRestore s t) :
    (returned s t).mem = callMemory s ∧ (returned s t).ms = none := by
  obtain ⟨_, mem, running, _⟩ := pop_fields post (n := 6) (by decide)
  exact ⟨mem, running⟩

set_option maxRecDepth 5000 in
theorem cleaned_return {a : Authority} {s t : Cpu} (entry : Entry a s) (post : BeforeRestore s t) :
    Replay s.rip (continuation s) (afterPop s t 6) [⟨s.rip + 126#64, some (s.regs.rsp, 8), none⟩] (returned s t) := by
  let u := afterPop s t 6
  obtain ⟨sp, mem, running, pc⟩ := pop_fields post (n := 6) (by decide)
  have loaded : ImageLoaded s.rip u.mem := by
    change ImageLoaded s.rip (afterPop s t 6).mem
    rw [mem]
    exact caller_image_after entry (fun _ => call_memory_outside entry)
  have sameSp : u.regs.rsp = s.regs.rsp := by
    change (afterPop s t 6).regs.rsp = _
    rw [sp, spillAddress]
    exact BitVec.sub_zero _
  have target : continuation u = continuation s := by
    change (afterPop s t 6).mem.readSize .q u.regs.rsp = _
    rw [mem, sameSp]
    exact caller_return_word entry
  have stepped : step instructions[43]! u = returned s t := by
    change step ⟨.ret, 1⟩ u = _
    have canonicalTarget : canonical (continuation u) = true := by rw [target]; exact entry.returnCanonical
    rw [return_effect u running canonicalTarget, sameSp]
    change (u.setReg .q .rsp (s.regs.rsp + 8#64)).setRip (continuation u) = _
    rw [target]
    rfl
  have retired := retire_at (u := u) entry 43 loaded running pc stepped
  change Replay s.rip (continuation s) u [⟨u.rip, some (u.regs.rsp, 8), none⟩] _ at retired
  have lastPc : u.rip = s.rip + 126#64 := pc
  rwa [sameSp, lastPc] at retired

end Discv5.LookupDistances.X86_64
