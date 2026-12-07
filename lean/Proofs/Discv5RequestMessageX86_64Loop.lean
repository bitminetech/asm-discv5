import Proofs.Discv5RequestMessageX86_64Distance

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in)

set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

private theorem loaded_halfword (old x : Address) :
    Value.writeView .d old (Value.zext .w x) = (x.truncate 16).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  change (x.toNat &&& (2^16-1) &&& (2^32-1)) = ((x.setWidth 16).setWidth 64).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have small := Nat.mod_lt x.toNat (show 0 < 2^16 by decide)
  rw [Nat.mod_eq_of_lt (show x.toNat % 2 ^ 16 < 2^32 by omega),
    Nat.mod_eq_of_lt (show x.toNat % 2 ^ 16 < 2^64 by omega)]

private theorem distance_ea {s t : Cpu} {n : Nat} (registers : LoopCursor s t 31 n) (limit : n < 3) :
    distanceEa.addr t (sitePC s.rip 32) = distanceAddress s n := by
  unfold distanceEa distanceAddress
  simp only [Ea.addr, Ea.offset, Regs.get, registers.requestReg, registers.count]
  have small : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases small with rfl | rfl | rfl <;> simp [Scale.toVal, BitVec.add_assoc] <;> rfl

private theorem distance_stable {auth : Authority} {s t : Cpu} {n : Nat}
    (entry : Entry auth s) (before : LoopCursor s t 31 n) (limit : n < 3) :
    t.mem.readSize .w (distanceAddress s n) = s.mem.readSize .w (distanceAddress s n) := by
  unfold Mem.readSize
  apply Mem.readN_congr
  intro i hi
  unfold distanceAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply before.cursor.frame.outside
  exact stable_outside entry (r := requestLoan s) (by simp [readRegions])
    (offset_in (entry.inputsValid _ (by simp [readRegions])) (show 140 + 2 * n + i < 146 by
      change i < 2 at hi
      omega))

def distanceGuardTrace (s : Cpu) : List Access :=
  [readEvent s.rip 28 (request s + 136#64) 1, event s.rip 29, event s.rip 30]

def distanceIterationTrace (s : Cpu) (n : Nat) : List Access :=
  let off := 10 + (encodedDistances s n).length
  [readEvent s.rip 31 (distanceAddress s n) 2, event s.rip 32, callEvent s 33] ++
    (scalarTrace (uintTarget s.rip) (spillAddress s 8) (source s + BitVec.ofNat 64 off)
      ((distanceWord s n).zeroExtend 64)).map adaptUInt ++
    [event s.rip 34, event s.rip 35, event s.rip 36]

def distanceTrace (s : Cpu) (start : Nat) : Nat → List Access
  | 0 => distanceGuardTrace s
  | steps + 1 => distanceGuardTrace s ++ distanceIterationTrace s start ++ distanceTrace s (start + 1) steps

theorem loop_step {auth : Authority} {s t : Cpu} (callee : CheckedUInt) (entry : Entry auth s)
    (n : Nat) (valid : n < distanceCount s) (cap : distanceCount s ≤ 3) (before : LoopCursor s t 31 n) :
    ∃ u, Replay s.rip (continuation s) t (distanceIterationTrace s n) u ∧ LoopCursor s u 28 (n + 1) ∧
      (distanceIterationTrace s n).length ≤ 75 ∧ TraceGranted auth s (distanceIterationTrace s n) := by
  have limit : n < 3 := by omega
  obtain ⟨load, c32⟩ := before.cursor.movxAt (j := 32) entry .w .rsi distanceEa 9 (distanceAddress s n)
    rfl rfl (distance_ea before limit) rfl
  let a := movePC t .rsi (Value.writeView .d (t.regs.get .rsi) (Value.zext .w (t.readMem .w (distanceAddress s n))))
    (sitePC s.rip 32)
  have c32' : Cursor s 32 a := c32
  have val : a.regs.rsi = (distanceWord s n).zeroExtend 64 := by
    change Value.writeView .d (t.regs.get .rsi) (Value.zext .w (t.mem.readSize .w (distanceAddress s n))) = _
    rw [loaded_halfword, distance_stable entry before limit]
    rfl
  obtain ⟨prepare, c33⟩ := c32'.moveAt (j := 33) entry .rdi .rbp 3 rfl rfl
  let b := movePC a .rdi a.regs.rbp (sitePC s.rip 33)
  have c33' : Cursor s 33 b := c33
  let off := 10 + (encodedDistances s n).length
  let word := (distanceWord s n).zeroExtend 64
  have limitWrite : off + (uintBytes word).length ≤ 37 := by
    have one := uint_bound word
    have prior := distance_bound s n
    unfold off
    omega
  obtain ⟨c, events, step, c34, sp, memory, endpoint, kept, bound, exactTrace, safe⟩ :=
    call_uint callee entry c33' before.sp (-10123#64) rfl (distance_call_target s.rip) (site_add _ 33 34 5#64 rfl)
      off word limitWrite before.place val
  obtain ⟨advance, c35⟩ := c34.moveAt (j := 35) entry .rbp .rax 3 rfl rfl
  obtain ⟨counter, c36⟩ := c35.incAt (j := 36) entry .r13 rfl rfl
  obtain ⟨back, c28⟩ := c36.jumpAt (j := 28) entry (-37#64) rfl rfl
  have pos : 10 + (encodedDistances s (n + 1)).length = off + (uintBytes word).length := by
    unfold off word
    rw [append_distance s n valid, List.length_append, Nat.add_assoc]
  have nextTemp : SameTemp s c.mem (normalizedDistances s (n + 1)) := by
    have prev : SameTemp s b.mem (normalizedDistances s n) := before.memory
    have withCall := (temp_call_eq entry b.mem (sitePC s.rip 34)).trans prev
    have data := withCall.written (source s + BitVec.ofNat 64 off) (uintBytes word)
    rw [memory]
    refine data.trans ?_
    unfold normalizedDistances off at *
    rw [append_distance s n valid, writeBytes_append]
    have offset : distanceStart s + BitVec.ofNat 64 (encodedDistances s n).length =
        source s + BitVec.ofNat 64 (10 + (encodedDistances s n).length) := by
      unfold distanceStart
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [offset]
    exact fun _ _ => rfl
  have scratchReg : c.regs.r15 = scratch s := by
    have saved := congrArg Regs.r15 kept
    exact saved.trans before.scratchReg
  have requestReg : c.regs.rbx = request s := by
    have saved := congrArg Regs.rbx kept
    exact saved.trans before.requestReg
  have headerReg : c.regs.r12 = prefixEnd s := by
    have saved := congrArg Regs.r12 kept
    exact saved.trans before.header
  have countReg : c.regs.r13 = BitVec.ofNat 64 n := by
    have saved := congrArg Regs.r13 kept
    exact saved.trans before.count
  rw [exactTrace] at step bound safe
  refine ⟨_, ?_, ⟨c28, sp, scratchReg, requestReg, headerReg, ?_, ?_, nextTemp⟩, ?_, ?_⟩
  · simpa only [distanceIterationTrace, off, word, List.append_assoc, List.cons_append, List.nil_append] using
      load.append (prepare.append (step.append (advance.append (counter.append back))))
  · rw [pos]
    exact endpoint
  · change c.regs.r13 + 1#64 = BitVec.ofNat 64 (n + 1)
    rw [countReg, BitVec.ofNat_add]
  · unfold off word at bound
    simp only [distanceIterationTrace, List.length_append, List.length_cons, List.length_map, List.length_nil]
    omega
  · have fit : (140 + 2 * n) + 2 ≤ (requestLoan s).size := by
      change 140 + 2 * n + 2 ≤ 146
      omega
    have read := grant_read_loan entry 31 (requestLoan s) (by simp [readRegions]) (140 + 2 * n) 2 fit
    have before := grants_cons read (grants_cons (grant_plain entry 32) (grants_nil _ _))
    have after := grants_cons (grant_plain entry 34) (grants_cons (grant_plain entry 35)
      (grants_cons (grant_plain entry 36) (grants_nil _ _)))
    simpa only [distanceIterationTrace, off, word, distanceAddress, requestLoan, List.append_assoc,
      List.cons_append, List.nil_append] using grants_append before (grants_append safe after)

theorem distance_loop {auth : Authority} {s u : Cpu} (callee : CheckedUInt) (entry : Entry auth s) (n : Nat)
    (cap : distanceCount s ≤ 3) (valid : n ≤ distanceCount s) (before : LoopCursor s u 28 n) :
    ∃ t, Replay s.rip (continuation s) u (distanceTrace s n (distanceCount s - n)) t ∧
      LoopCursor s t 37 (distanceCount s) ∧ (distanceTrace s n (distanceCount s - n)).length ≤ 78 * (distanceCount s - n) + 3 ∧
      TraceGranted auth s (distanceTrace s n (distanceCount s - n)) := by
  obtain ⟨t, guard, decision⟩ := guard_loop entry n cap valid before
  have guardSafe : TraceGranted auth s (distanceGuardTrace s) :=
    grants_cons (grant_read_loan entry 28 (requestLoan s) (by simp [readRegions]) 136 1
      (show 136 + 1 ≤ 146 by decide))
      (grants_cons (grant_plain entry 29) (grants_cons (grant_plain entry 30) (grants_nil _ _)))
  by_cases more : n < distanceCount s
  · rw [if_pos more] at decision
    obtain ⟨next, body, cursor, bodyBound, bodySafe⟩ := loop_step callee entry n more cap decision
    obtain ⟨last, rest, exit, restBound, restSafe⟩ := distance_loop callee entry (n + 1) cap (by omega) cursor
    have sub : distanceCount s - n = distanceCount s - (n + 1) + 1 := by omega
    have guardLength : (distanceGuardTrace s).length = 3 := rfl
    refine ⟨last, ?_, exit, ?_, ?_⟩
    · rw [sub, distanceTrace]
      exact (guard.append body).append rest
    · calc
        (distanceTrace s n (distanceCount s - n)).length =
          3 + (distanceIterationTrace s n).length +
            (distanceTrace s (n + 1) (distanceCount s - (n + 1))).length := by
          rw [sub, distanceTrace]
          simp only [List.length_append, guardLength]
        _ ≤ 78 * (distanceCount s - n) + 3 := by omega
    · rw [sub, distanceTrace]
      exact grants_append (grants_append guardSafe bodySafe) restSafe
  · rw [if_neg more] at decision
    have done : n = distanceCount s := by omega
    have sub : distanceCount s - n = 0 := by omega
    refine ⟨t, ?_, done ▸ decision, ?_, ?_⟩
    · rw [sub]
      exact guard
    · rw [sub]
      change 3 ≤ 3
      exact Nat.le_refl _
    · rw [sub]
      exact guardSafe
termination_by distanceCount s - n
decreasing_by omega

end Discv5.RequestMessage.X86_64
