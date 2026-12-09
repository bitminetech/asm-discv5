import Proofs.Discv5EmitFoundX86_64Prepare
import Proofs.Discv5BucketX86_64Saved

namespace Discv5.EmitFound.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spills spillRegister spill_one_less writeN_outside read_write_word
  read_word_unchanged offset_in immediate_add pop_effect return_effect)

attribute [local irreducible] byteList

set_option maxRecDepth 9500
set_option maxHeartbeats 1350000

theorem spill_nat {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) {i : Nat} (fit : i ≤ 8) :
    (spillAddress s i).toNat = s.regs.rsp.toNat - 8 * i := by
  have small : 8 * i < 2^64 := by omega
  have enough := entry.stackLower
  unfold spillAddress
  rw [BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * i)).toNat ≤ s.regs.rsp.toNat; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

theorem separate_spills {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    {m n : Nat} (first : m ≤ 8) (second : n ≤ 8) (different : m ≠ n) :
    ∀ i < 8, ∀ j < 8,
      spillAddress s m + BitVec.ofNat 64 i ≠ spillAddress s n + BitVec.ofNat 64 j := by
  intro i hi j hj same
  have eq := congrArg BitVec.toNat same
  have mValue := spill_nat entry first
  have nValue := spill_nat entry second
  have stackBound := s.regs.rsp.isLt
  have stackLower := entry.stackLower
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    mValue, nValue, Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega)] at eq
  by_cases hm : m = 0
  · subst m
    have positive : 0 < n := by omega
    have within : s.regs.rsp.toNat - 8 * n + j < 2^64 := by omega
    rw [Nat.mul_zero, Nat.sub_zero, Nat.mod_eq_of_lt within] at eq
    have withinReturn := (entry.readValid (returnSlot s) (by simp))
    change s.regs.rsp.toNat + 8 ≤ 2^64 at withinReturn
    rw [Nat.mod_eq_of_lt (show s.regs.rsp.toNat + i < 2^64 by omega)] at eq
    omega
  · by_cases hn : n = 0
    · subst n
      have within : s.regs.rsp.toNat - 8 * m + i < 2^64 := by omega
      have withinReturn := (entry.readValid (returnSlot s) (by simp))
      change s.regs.rsp.toNat + 8 ≤ 2^64 at withinReturn
      rw [Nat.mul_zero, Nat.sub_zero, Nat.mod_eq_of_lt within,
        Nat.mod_eq_of_lt (show s.regs.rsp.toNat + j < 2^64 by omega)] at eq
      omega
    · rw [Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * m + i < 2^64 by omega),
        Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * n + j < 2^64 by omega)] at eq
      omega

theorem saved_spill {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s)
    (n : Nat) (fits : n ≤ 6) {j : Nat} (saved : j < n) :
    (spills s n).readSize .q (spillAddress s (j + 1)) = s.regs.get (spillRegister j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases same : j = n
    · subst j
      exact read_write_word _ _ _
    · have frame : ((spills s n).writeSize .q (spillAddress s (n + 1)) (s.regs.get (spillRegister n))).readSize
          .q (spillAddress s (j + 1)) = (spills s n).readSize .q (spillAddress s (j + 1)) := by
        apply read_word_unchanged
        intro i within
        exact writeN_outside _ _ _ _ 8 (separate_spills entry (by omega) (by omega) (by omega) i within)
      rw [frame]
      exact ih (by omega) (by omega)

structure ReturnReady (s u : Cpu) : Prop where
  here : u.rip = sitePC s.rip 27
  live : u.ms = none
  rsp : u.regs.rsp = spillAddress s 7
  authority : AuthorityFrame s u.mem
  spills : ∀ i < 6, u.mem.readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i)

def gapRemoved (s u : Cpu) : Cpu :=
  arithmeticAt u .rsp (spillAddress s 6) (sitePC s.rip 28) (Flags.add .q u.regs.rsp 8 u.flags)

theorem remove_gap {g : Grants} {extent : Nat} {s u : Cpu} (entry : Entry g extent s) (ready : ReturnReady s u) :
    Replay s.rip (continuation s) u [plain s 27] (gapRemoved s u) := by
  apply run_site entry ready.authority 27 ready.live ready.here
  · change step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ u = _
    rw [immediate_add u .rsp 8 4 ready.live]
    have next : u.rip + 4#64 = sitePC s.rip 28 := ready.here ▸ adjacent s.rip 27 28 4 rfl
    have old : u.regs.rsp + 8#64 = spillAddress s 6 := by rw [ready.rsp, ← spill_one_less s 6, BitVec.sub_add_cancel]
    change arithmeticAt u .rsp (u.regs.rsp + 8#64) (u.rip + 4#64) (Flags.add .q u.regs.rsp 8 u.flags) = _
    rw [next, old]
    rfl
  · change (⟨u.rip, 4, none, none⟩ : Access) = _
    rw [ready.here]
    rfl

def restoredRegisters (initial : Regs) : Nat → Regs → Regs
  | 0, regs => regs
  | n + 1, regs => (restoredRegisters initial n regs).set (spillRegister (5 - n)) (initial.get (spillRegister (5 - n)))

def popState (s u : Cpu) (n : Nat) : Cpu :=
  let start := gapRemoved s u
  { start with
    regs := (restoredRegisters s.regs n start.regs).set .rsp (spillAddress s (6 - n))
    rip := s.rip + BitVec.ofNat 64 offsets[28 + n]! }

theorem restored_only_spills (initial regs : Regs) (n : Nat) :
    (restoredRegisters initial n regs).rsp = regs.rsp ∧ (restoredRegisters initial n regs).rax = regs.rax := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have split : 5 - n = 0 ∨ 5 - n = 1 ∨ 5 - n = 2 ∨ 5 - n = 3 ∨ 5 - n = 4 ∨ 5 - n = 5 := by omega
    unfold restoredRegisters
    rcases split with h | h | h | h | h | h <;> simpa only [h] using ih

def popEvent (s : Cpu) (n : Nat) : Access :=
  ⟨s.rip + BitVec.ofNat 64 offsets[28 + n]!, if n < 4 then 2 else 1, some (spillAddress s (6 - n), 8), none⟩

def popTrace (s : Cpu) : Nat → List Access
  | 0 => []
  | n + 1 => popTrace s n ++ [popEvent s n]

theorem recover_one {g : Grants} {extent : Nat} {s u : Cpu} (entry : Entry g extent s) (ready : ReturnReady s u)
    (n : Nat) (fit : n < 6) :
    Replay s.rip (continuation s) (popState s u n) [popEvent s n] (popState s u (n + 1)) := by
  let v := popState s u n
  let i : Site := ⟨28+n, by omega⟩
  let len := if n < 4 then 2 else 1
  have index : 28 + (n + 1) = 28 + n + 1 := by omega
  have op : instructions[28+n]! = ⟨.pop .q (.reg (spillRegister (5-n))), len⟩ ∧
      offsets[28+n]! + len = offsets[28+n+1]! := by
    have split : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases split with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have nextPC : v.rip + BitVec.ofNat 64 len = (popState s u (n + 1)).rip := by
    change s.rip + BitVec.ofNat 64 offsets[28+n]! + BitVec.ofNat 64 len = s.rip + BitVec.ofNat 64 offsets[28+(n+1)]!
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, op.2, index]
  have nextSP : v.regs.rsp + 8#64 = spillAddress s (6 - (n+1)) := by
    change spillAddress s (6 - n) + 8#64 = spillAddress s (6 - (n+1))
    rw [← show 6 - (n+1) + 1 = 6 - n by omega, ← spill_one_less, BitVec.sub_add_cancel]
  have recovered : v.mem.readSize .q v.regs.rsp = s.regs.get (spillRegister (5-n)) := by
    change u.mem.readSize .q (spillAddress s (6-n)) = _
    rw [← show 5 - n + 1 = 6 - n by omega]
    exact ready.spills _ (by omega)
  have effect : step instructions[i]! v = popState s u (n+1) := by
    change step instructions[28+n]! v = _
    rw [op.1, pop_effect v _ _ ready.live, recovered, nextPC, nextSP]
    simp only [Cpu.setReg, Value.writeView_q, Cpu.setRip, Bool.false_eq_true, if_false]
    have split : 5 - n = 0 ∨ 5 - n = 1 ∨ 5 - n = 2 ∨ 5 - n = 3 ∨ 5 - n = 4 ∨ 5 - n = 5 := by omega
    rcases split with h | h | h | h | h | h <;> simp only [v, popState, restoredRegisters, h] <;> rfl
  apply run_site (u := v) entry ready.authority i ready.live rfl (popEvent s n) effect
  change observe v instructions[28+n]! = _
  rw [op.1]
  rfl

theorem recover_all {g : Grants} {extent : Nat} {s u : Cpu} (entry : Entry g extent s) (ready : ReturnReady s u)
    (n : Nat) (fit : n ≤ 6) :
    Replay s.rip (continuation s) (gapRemoved s u) (popTrace s n) (popState s u n) := by
  induction n with
  | zero => exact .done _
  | succ n ih => exact (ih (by omega)).append (recover_one entry ready n (by omega))

def returned (s u : Cpu) : Cpu :=
  registerAt (popState s u 6) .rsp (s.regs.rsp + 8#64) (continuation s)

theorem return_read {g : Grants} {extent : Nat} {s u : Cpu} (entry : Entry g extent s)
    (frame : AuthorityFrame s u.mem) : u.mem.readSize .q s.regs.rsp = continuation s := by
  apply read_word_unchanged
  intro i within
  have a := offset_in (entry.readValid (returnSlot s) (by simp)) within
  exact frame _ ((entry.stacksApart (returnSlot s) (by simp [readRegions])).1 _ a)
    ((entry.stacksApart (returnSlot s) (by simp [readRegions])).2 _ a)
    (entry.bufferApart (returnSlot s) (by simp [readRegions]) _ a)

def returnTrace (s : Cpu) : List Access := [plain s 27] ++ popTrace s 6 ++ [readAccess s 34 s.regs.rsp]

theorem final_step {g : Grants} {extent : Nat} {s v : Cpu} (entry : Entry g extent s)
    (frame : AuthorityFrame s v.mem) (live : v.ms = none)
    (ip : v.rip = sitePC s.rip 34) (rsp : v.regs.rsp = s.regs.rsp) :
    Replay s.rip (continuation s) v [readAccess s 34 s.regs.rsp]
      (registerAt v .rsp (s.regs.rsp + 8#64) (continuation s)) := by
  have read : continuation v = continuation s := by
    change v.mem.readSize .q v.regs.rsp = _
    rw [rsp]
    exact return_read entry frame
  have back : step instructions[34]! v = registerAt v .rsp (s.regs.rsp + 8#64) (continuation s) := by
    change step ⟨.ret, 1⟩ v = _
    have checked : canonical (Discv5.Bucket.X86_64.continuation v) = true :=
      (congrArg canonical read).trans entry.returnCanonical
    refine (return_effect v live checked).trans ?_
    change registerAt v .rsp (v.regs.rsp + 8#64) (continuation v) = _
    rw [rsp, read]
  apply run_site entry frame 34 live ip (readAccess s 34 s.regs.rsp) back
  change (⟨v.rip, 1, some (v.regs.rsp, 8), none⟩ : Access) = _
  rw [ip, rsp]
  rfl

theorem pop_state_live (s u : Cpu) (n : Nat) : (popState s u n).ms = u.ms := by
  dsimp only [popState, gapRemoved, arithmeticAt, registerAt]

theorem return_path {g : Grants} {extent : Nat} {s u : Cpu} (entry : Entry g extent s) (ready : ReturnReady s u) :
    Replay s.rip (continuation s) u (returnTrace s) (returned s u) := by
  let v := popState s u 6
  have rsp : v.regs.rsp = s.regs.rsp := BitVec.sub_zero _
  have ip : v.rip = sitePC s.rip 34 := rfl
  have memory : v.mem = u.mem := rfl
  have liveEq : v.ms = u.ms := pop_state_live s u 6
  have frame : AuthorityFrame s v.mem := by rw [memory]; exact ready.authority
  have tail : Replay s.rip (continuation s) v [readAccess s 34 s.regs.rsp]
      (registerAt v .rsp (s.regs.rsp + 8#64) (continuation s)) :=
    final_step (s := s) (v := v) entry frame (liveEq.trans ready.live) ip rsp
  have recovered : Replay s.rip (continuation s) (gapRemoved s u) (popTrace s 6) v :=
    recover_all entry ready 6 (by decide)
  have gap : Replay s.rip (continuation s) u [plain s 27] (gapRemoved s u) := remove_gap entry ready
  exact (gap.append recovered).append tail

end Discv5.EmitFound.X86_64
