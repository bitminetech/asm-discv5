import Proofs.Discv5RequestMessageARM64Trace

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 14000
set_option maxHeartbeats 2300000

theorem loop_step {s a : State} (callee : CheckedUInt) (entry : Entry s) (n : Nat)
    (valid : n < distanceCount s) (cap : distanceCount s ≤ 3) (before : LoopCursor s a 34 n) :
    ∃ t, Replay s.pc (returnPC s) a (distanceIterationTrace s n) t ∧
      LoopCursor s t 31 (n + 1) ∧ (distanceIterationTrace s n).length ≤ 52 ∧ TraceGranted s (distanceIterationTrace s n) := by
  obtain ⟨b, read, ready, ptr, value⟩ := load_distance entry n valid cap before
  let off := 10 + (encodedDistances s n).length
  let word := (distanceWord s n).zeroExtend 64
  have room : off + (uintBytes word).length ≤ 37 := by
    have limit := distance_bound s n
    have scalar := uint_bound word
    have idx : n ≤ 2 := by omega
    unfold off
    omega
  obtain ⟨c, events, accepted, complete, call, c38, memory, pointer, kept, bound, uintSafe⟩ :=
    call_uint (j := 38) callee entry ready.cursor (-10420#64) rfl rfl (distance_call_target s.pc)
      off word room ptr value
  obtain ⟨move, c39⟩ := c38.moveAt (j := 39) entry 20 0 (by decide) (by decide) rfl rfl
  obtain ⟨add, c40⟩ := c39.addAt (j := 40) entry 22 22 1 (by decide) (by decide) rfl rfl
  obtain ⟨jump, c31⟩ := c40.jumpAt (j := 31) entry (-36#64) rfl rfl
  have scratch : c.readReg64 (.gpr 28) = ARM64.scratch s :=
    (kept 28 (by decide) (by decide)).trans ready.scratchReg
  have request : c.readReg64 (.gpr 19) = ARM64.request s :=
    (kept 19 (by decide) (by decide)).trans ready.requestReg
  have header : c.readReg64 (.gpr 21) = requestPrefixEnd s :=
    (kept 21 (by decide) (by decide)).trans ready.headerPtr
  have counter : c.readReg64 (.gpr 22) = BitVec.ofNat 64 n :=
    (kept 22 (by decide) (by decide)).trans ready.counter
  have len : 10 + (encodedDistances s (n + 1)).length = off + (uintBytes word).length := by
    unfold off word
    rw [append_distance s n valid, List.length_append, Nat.add_assoc]
  have mem : c.mem = (afterStoreMemory s).writeBytes (distanceStart s) (encodedDistances s (n + 1)) := by
    rw [memory, ready.contents, append_distance s n valid, Discv5.Copy.ARM64.writeBytes_append]
    show _ = (Memory.writeBytes _ _ _)
    unfold off distanceStart
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have trace : events = scalarTrace (uintTarget s.pc) (source s + BitVec.ofNat 64 off) word :=
    (uint_call_trace callee accepted complete).trans (scalar_trace_eq _ _ _ _ rfl ptr value)
  rw [trace] at call bound uintSafe
  refine ⟨_, ?_, ⟨c31, ?_, ?_, ?_, ?_, ?_, mem⟩, ?_, ?_⟩
  · simpa only [distanceIterationTrace, off, word, List.append_assoc, List.cons_append, List.nil_append]
      using read.append (call.append (move.append (add.append jump)))
  · exact (write_other _ 22 28 _ _ (by decide)).trans ((write_other _ 20 28 _ _ (by decide)).trans scratch)
  · exact (write_other _ 22 19 _ _ (by decide)).trans ((write_other _ 20 19 _ _ (by decide)).trans request)
  · exact (write_other _ 22 21 _ _ (by decide)).trans ((write_other _ 20 21 _ _ (by decide)).trans header)
  · rw [len]
    exact (write_other _ 22 20 _ _ (by decide)).trans ((write_same _ 20 _ _ (by decide)).trans pointer)
  · have equal : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by rw [BitVec.ofNat_add]
    exact (write_same _ 22 _ _ (by decide)).trans
        ((congrArg (· + 1#64) ((write_other _ 20 22 _ _ (by decide)).trans counter)).trans equal)
  · unfold off word at bound
    simp only [distanceIterationTrace, List.length_append, List.length_cons, List.length_map, List.length_nil]
    omega
  · have fit : 140 + 2 * n + 2 ≤ (requestLoan s).size := by
      change 140 + 2 * n + 2 ≤ 146
      omega
    have indexed : Granted s (readEvent s.pc 35 (distanceAddress s n) 2) :=
      grant_input entry 35 (requestLoan s) (140 + 2 * n) 2 (by simp [readRegions]) fit
    have before := grants_cons (grant_plain entry 34) (grants_cons indexed
      (grants_cons (grant_plain entry 36) (grants_nil _)))
    have after := grants_cons (grant_plain entry 38) (grants_cons (grant_plain entry 39)
      (grants_cons (grant_plain entry 40) (grants_nil _)))
    simpa only [distanceIterationTrace, off, word, List.append_assoc, List.cons_append, List.nil_append] using
      grants_append before (grants_append uintSafe after)

theorem distance_loop {s u : State} (callee : CheckedUInt) (entry : Entry s) (n : Nat)
    (cap : distanceCount s ≤ 3) (valid : n ≤ distanceCount s) (before : LoopCursor s u 31 n) :
    ∃ t, Replay s.pc (returnPC s) u (distanceTrace s n (distanceCount s - n)) t ∧
      LoopCursor s t 41 (distanceCount s) ∧
      (distanceTrace s n (distanceCount s - n)).length ≤ 55 * (distanceCount s - n) + 3 ∧
      TraceGranted s (distanceTrace s n (distanceCount s - n)) := by
  obtain ⟨t, guard, decision⟩ := guard_loop entry n cap valid before
  have guardSafe : TraceGranted s (distanceGuardTrace s) :=
    grants_cons (grant_input entry 31 (requestLoan s) 136 1 (by simp [readRegions]) (show 136 + 1 ≤ 146 by decide))
      (grants_cons (grant_plain entry 32) (grants_cons (grant_plain entry 33) (grants_nil _)))
  by_cases more : n < distanceCount s
  · rw [if_pos more] at decision
    obtain ⟨next, body, cursor, bodyBound, bodySafe⟩ := loop_step callee entry n more cap decision
    obtain ⟨last, rest, exit, restBound, restSafe⟩ := distance_loop callee entry (n + 1) cap (by omega) cursor
    have sub : distanceCount s - n = distanceCount s - (n + 1) + 1 := by omega
    have guardLength : (distanceGuardTrace s).length = 3 := rfl
    refine ⟨last, ?_, exit, ?_, ?_⟩
    · rw [sub, distanceTrace]
      exact guard.append (body.append rest)
    · calc
        (distanceTrace s n (distanceCount s - n)).length =
            3 + (distanceIterationTrace s n).length +
              (distanceTrace s (n + 1) (distanceCount s - (n + 1))).length := by
          rw [sub, distanceTrace]
          simp only [List.length_append, guardLength, Nat.add_assoc]
        _ ≤ 55 * (distanceCount s - n) + 3 := by omega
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

end Discv5.RequestMessage.ARM64
