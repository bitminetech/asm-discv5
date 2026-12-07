import Proofs.Discv5RequestMessageX86_64Scalar

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spills spillAddress offset_in)

set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

def encodedDistances (s : Cpu) (n : Nat) : List (BitVec 8) :=
  distanceBody ((distances s).take n)

def distanceStart (s : Cpu) : Address := source s + 10#64

def normalizedDistances (s : Cpu) (n : Nat) : Mem :=
  StoreBE.X86_64.writeBytes (StoreBE.X86_64.writeBytes (spills s 6) (source s) (prefixBytes s))
    (distanceStart s) (encodedDistances s n)

structure LoopCursor (s t : Cpu) (i : Site) (n : Nat) : Prop where
  cursor : Cursor s i t
  sp : t.regs.rsp = spillAddress s 7
  scratchReg : t.regs.r15 = scratch s
  requestReg : t.regs.rbx = request s
  header : t.regs.r12 = prefixEnd s
  place : t.regs.rbp = source s + BitVec.ofNat 64 (10 + (encodedDistances s n).length)
  count : t.regs.r13 = BitVec.ofNat 64 n
  memory : SameTemp s t.mem (normalizedDistances s n)

theorem distance_list_len (s : Cpu) : (distances s).length = distanceCount s := by simp [distances]

theorem distance_list_index (s : Cpu) (n : Nat) (valid : n < distanceCount s) :
    (distances s)[n]'(by rw [distance_list_len]; exact valid) = distanceWord s n := by simp [distances]

private theorem take_after {a : Type} (xs : List a) (n : Nat) (fit : n < xs.length) :
    xs.take (n + 1) = xs.take n ++ [xs[n]] := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons _ _ => rfl
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons head tail =>
      simp only [List.take_succ_cons, List.cons_append]
      exact congrArg (List.cons head) (ih tail (by simpa using fit))

theorem append_distance (s : Cpu) (n : Nat) (valid : n < distanceCount s) :
    encodedDistances s (n + 1) = encodedDistances s n ++ uintBytes ((distanceWord s n).zeroExtend 64) := by
  unfold encodedDistances distanceBody
  rw [take_after _ _ (by rw [distance_list_len]; exact valid), List.flatMap_append]
  simp [distance_list_index s n valid, uintBytes]

theorem distance_bound (s : Cpu) (n : Nat) : (encodedDistances s n).length ≤ 9 * n := by
  have bound := distance_payload_bound ((distances s).take n)
  have cut : ((distances s).take n).length ≤ n := by rw [List.length_take]; exact Nat.min_le_left _ _
  unfold encodedDistances
  omega

theorem prepare_loop {auth : Authority} {s t : Cpu} (entry : Entry auth s) (before : Dispatch s t 25) :
    ∃ u, Replay s.rip (continuation s) t [event s.rip 25, event s.rip 26, event s.rip 27] u ∧ LoopCursor s u 28 0 := by
  obtain ⟨move, c26⟩ := before.cursor.moveAt (j := 26) entry .r12 .rbp 3 rfl rfl
  obtain ⟨inc, c27⟩ := c26.incAt (j := 27) entry .rbp rfl rfl
  obtain ⟨zero, c28⟩ := c27.zeroCounter entry
  refine ⟨_, move.append (inc.append zero), ⟨c28, before.sp, before.scratchReg, before.requestReg,
    before.tempReg, ?_, rfl, ?_⟩⟩
  · change t.regs.rbp + 1#64 = source s + 10#64
    rw [before.tempReg, prefixEnd, BitVec.add_assoc]
    rfl
  · simpa only [normalizedDistances, encodedDistances, List.take_zero, distanceBody, List.flatMap_nil,
      StoreBE.X86_64.writeBytes] using id_prefix entry before

private theorem read_type_byte (m : Mem) (p : Address) :
    m.readSize .b p = (m.read p).setWidth 64 := by
  change ((0#64 <<< 8) ||| (m.read p).setWidth 64) = _
  simp

private theorem and_byte (value : BitVec 8) :
    Value.trunc .d (Value.zext .b (value.setWidth 64)) = value.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  change (value.setWidth 64).toNat &&& (2^8-1) &&& (2^32-1) = (value.setWidth 64).toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show value.toNat < 2^64 by have := value.isLt; omega),
    Nat.and_two_pow_sub_one_of_lt_two_pow value.isLt,
    Nat.and_two_pow_sub_one_of_lt_two_pow (show value.toNat < 2^32 by have := value.isLt; omega)]

theorem size_at_loop {auth : Authority} {s t : Cpu} (entry : Entry auth s) (n : Nat)
    (before : LoopCursor s t 28 n) :
    ∃ u, Replay s.rip (continuation s) t [readEvent s.rip 28 (request s + 136#64) 1] u ∧
      LoopCursor s u 29 n ∧ u.regs.rax = BitVec.ofNat 64 (distanceCount s) := by
  have address : (relative .rbx 136).addr t (sitePC s.rip 29) = request s + 136#64 := by
    simp [Ea.addr, Ea.offset, relative, MsgFinish.X86_64.relative, Regs.get, before.requestReg]
  obtain ⟨read, c29⟩ := before.cursor.movxAt (j := 29) entry .b .rax (relative .rbx 136) 7
    (request s + 136#64) rfl rfl address rfl
  refine ⟨_, read, ⟨c29, before.sp, before.scratchReg, before.requestReg, before.header, before.place,
    before.count, before.memory⟩, ?_⟩
  have stable : t.mem.read (request s + 136#64) = s.mem.read (request s + 136#64) :=
    before.cursor.frame.outside _ (stable_outside entry (r := requestLoan s) (by simp [readRegions])
      (offset_in (entry.inputsValid _ (by simp [readRegions])) (show 136 < 146 by decide)))
  change Value.trunc .d (Value.zext .b (t.mem.readSize .b (request s + 136#64))) = _
  rw [read_type_byte, stable, and_byte]
  symm
  exact BitVec.ofNat_toNat 64 (s.mem.read (request s + 136#64))

theorem guard_loop {auth : Authority} {s t : Cpu} (entry : Entry auth s) (n : Nat)
    (cap : distanceCount s ≤ 3) (le : n ≤ distanceCount s) (before : LoopCursor s t 28 n) :
    ∃ u, Replay s.rip (continuation s) t
      [readEvent s.rip 28 (request s + 136#64) 1, event s.rip 29, event s.rip 30] u ∧
      (if n < distanceCount s then LoopCursor s u 31 n else LoopCursor s u 37 n) := by
  obtain ⟨a, read, prepared, count⟩ := size_at_loop entry n before
  obtain ⟨cmp, c30⟩ := prepared.cursor.cmpAt (j := 30) entry .r13 .rax rfl rfl
  let b := cmpPC a .r13 .rax (sitePC s.rip 30)
  have c30' : Cursor s 30 b := c30
  have flags : b.flags.cf = decide (n < distanceCount s) := by
    change decide (Value.uval .q a.regs.r13 < Value.uval .q a.regs.rax) = _
    rw [prepared.count, count]
    simp only [Value.uval, Value.trunc, Size.mask,
      show ∀ x : Val, x &&& 18446744073709551615 = x from fun _ => BitVec.and_allOnes,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show distanceCount s < 2^64 by omega)]
  have keep (j : Site) (cursor : Cursor s j (b.setRip (sitePC s.rip j))) :
      LoopCursor s (b.setRip (sitePC s.rip j)) j n :=
    ⟨cursor, prepared.sp, prepared.scratchReg, prepared.requestReg, prepared.header,
      prepared.place, prepared.count, prepared.memory⟩
  by_cases more : n < distanceCount s
  · have test : Cc.ae.eval b.flags = false := by simp [Cc.eval, flags, more]
    obtain ⟨branch, c31⟩ := c30'.branchAt (j := 31) entry .ae 25 false rfl test rfl
    exact ⟨_, read.append (cmp.append branch), by rw [if_pos more]; exact keep 31 c31⟩
  · have test : Cc.ae.eval b.flags = true := by simp [Cc.eval, flags, more]
    obtain ⟨branch, c37⟩ := c30'.branchAt (j := 37) entry .ae 25 true rfl test rfl
    exact ⟨_, read.append (cmp.append branch), by rw [if_neg more]; exact keep 37 c37⟩

end Discv5.RequestMessage.X86_64
