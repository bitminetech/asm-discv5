import ImportedProofs.Discv5ENRDecode.ARM64PairInvariant

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Discv5.Zero.ARM64 (Within)
open Rlp.Reference

private theorem pairOutputEffect {base target encoded table out stack off wire rows s prepared t}
    (loan : PairLoan base target encoded table out stack)
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (present : pairValuePresent s) (setup : PairValueSetup s prepared)
    (continued : PairContinueResult base prepared t) :
    (∀ a, ¬ out.Contains a → ¬ Within (stack + 96#64) 8 a → t.mem.cells a = s.mem.cells a) ∧
      PairMemoryEffect out stack s.mem t.mem := by
  have slot : prepared.readReg64 .x17 = out.base + BitVec.ofNat 64 (pairSlotOffset s) := by
    rw [setup.output, pairOutputAddress_eq, inv.output]
  have output : prepared.readReg64 .x21 = out.base :=
    (setup.regs 21#5 (by decide) (by decide)).trans inv.output
  have fit := Nat.le_trans (pairSlotOffset_fits present) loan.outFit
  have prefixFit : 136 ≤ out.bytes := Nat.le_trans (by decide) loan.outFit
  have save : PairMemoryEffect out stack s.mem prepared.mem := by
    rw [setup.memory, inv.sp]
    exact PairMemoryEffect.saveWidth
  have after : PairMemoryEffect out stack prepared.mem t.mem := by
    rw [continued.memory]
    exact PairMemoryEffect.continued loan.outValid fit prefixFit slot output
  refine ⟨?_, save.trans after⟩
  intro a outNo stackNo
  have first : prepared.mem.cells a = s.mem.cells a := by
    rw [setup.memory, inv.sp]
    exact writeWord_outside _ _ _ (fun j hj eq => stackNo ⟨j, hj, eq⟩)
  rw [continued.memory, ← first]
  apply (pairContinuedMemory_frame base prepared).1
  · rw [slot]
    exact fun hit => outNo (sliceInRegion loan.outValid fit hit)
  · rw [output, ← BitVec.add_zero out.base]
    exact fun hit => outNo (sliceInRegion loan.outValid (off := 0) (n := 136) prefixFit hit)

structure PairExit (base : BitVec 64) (target : Callee → BitVec 64)
    (encoded table out : Region) (stack : BitVec 64) (off : Nat) (wire : ByteArray)
    (rows : Array Record) (start t : State) : Prop where
  live : t.status = .Running
  sp : t.sp = stack
  status : t.readReg64 .x0 = 4
  untouched : ∀ a, ¬ out.Contains a → ¬ Within (stack + 96#64) 8 a → t.mem.cells a = start.mem.cells a
  effect : PairMemoryEffect out stack start.mem t.mem
  memory : PairMemory base target encoded table out stack off wire rows t.mem
  branches : (t.pc = base + 0x494) ∨
    (t.pc = base + 0x3c8 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 →
        t.readReg64 (.gpr r) = start.readReg64 (.gpr r)))

private theorem pcOffsetsDistinct (base x y : BitVec 64) (h : x ≠ y) :
    base + x ≠ base + y := by
  intro same
  apply h
  have shifted : base + x - base = base + y - base := congrArg (· - base) same
  rwa [BitVec.add_comm base x, BitVec.add_sub_cancel, BitVec.add_comm base y, BitVec.add_sub_cancel] at shifted

theorem PairScanResult.exit {base target encoded table out stack off wire rows s t n}
    (loan : PairLoan base target encoded table out stack)
    (run : PairScanResult base (PairInvariant base target encoded table out stack off wire rows) s n t) :
    PairExit base target encoded table out stack off wire rows s t := by
  induction run with
  | @stop start final inv result terminal =>
    cases result with
    | exhausted _ done eq =>
      subst final
      exact ⟨inv.status, inv.sp, inv.code, fun _ _ _ => rfl,
        ⟨fun _ _ _ => rfl, fun _ _ h => h, fun _ => rfl⟩, inv.memory,
        .inr ⟨by simp only [pairBoundary, if_pos done, State.setPC], fun _ _ _ => rfl⟩⟩
    | keyRejected _ _ _ pc mem sp live code =>
      exact ⟨live, sp.trans inv.sp, code, fun a _ _ => congrArg (fun m : Memory => m.cells a) mem,
        mem.symm ▸ ⟨fun _ _ _ => rfl, fun _ _ h => h, fun _ => rfl⟩,
        mem.symm ▸ inv.memory, .inl pc⟩
    | valueMissing _ _ _ _ pc mem sp live code =>
      have effect : PairMemoryEffect out stack start.mem final.mem := by
        rw [mem, inv.sp]
        exact PairMemoryEffect.saveWidth
      refine ⟨live, sp.trans inv.sp, code, ?_, effect, pairMemory_after loan inv.memory effect, .inl pc⟩
      intro a _ apart
      rw [mem, inv.sp]
      exact writeWord_outside _ _ _ (fun j hj eq => apart ⟨j, hj, eq⟩)
    | valueProcessed prepared _ active accepted present setup continued =>
      have bad : pairContinuedRejected base prepared := by
        by_contra h
        have pc := continued.pc
        rw [if_neg h] at pc
        rcases terminal with term | term
        · exact pcOffsetsDistinct base 0x12c 0x3c8 (by decide) (pc.symm.trans term)
        · exact pcOffsetsDistinct base 0x12c 0x494 (by decide) (pc.symm.trans term)
      have ⟨untouched, effect⟩ := pairOutputEffect loan inv present setup continued
      have pc : final.pc = base + 0x494 := by simpa only [if_pos bad] using continued.pc
      exact ⟨continued.status, continued.stack.trans (setup.stack.trans inv.sp), continued.code,
        untouched, effect, pairMemory_after loan inv.memory effect, .inl pc⟩
  | @next start prepared middle final k inv advance _ tail =>
    obtain ⟨_, _, present, setup, continued, _⟩ := advance
    have ⟨untouched, effect⟩ := pairOutputEffect loan inv present setup continued
    refine ⟨tail.live, tail.sp, tail.status,
      fun a outNo stackNo => (tail.untouched a outNo stackNo).trans (untouched a outNo stackNo),
      effect.trans tail.effect, tail.memory, ?_⟩
    rcases tail.branches with stop | ⟨auth, ready⟩
    · exact .inl stop
    · refine .inr ⟨auth, fun r lower upper => ?_⟩
      have n25 : r ≠ 25#5 := fun h => (by decide : ¬ (25#5).toNat ≤ 24) (h ▸ upper)
      have n26 : r ≠ 26#5 := fun h => (by decide : ¬ (26#5).toNat ≤ 24) (h ▸ upper)
      exact (ready r lower upper).trans
        ((continued.regs r lower (by omega) n25).trans (setup.regs r lower n26))

theorem PairScanResult.initialInvariant {base inv s t n}
    (ran : PairScanResult base inv s n t) : inv s := by
  cases ran with
  | stop h => exact h
  | next h => exact h

theorem PairScanResult.authCount {base inv s t n}
    (ran : PairScanResult base inv s n t) (auth : t.pc = base + 0x3c8) :
    (t.readReg64 .x27).toNat = (s.readReg64 .x27).toNat + n := by
  induction ran with
  | @stop start final _ result _ =>
    cases result with
    | exhausted _ _ equal => subst final; rfl
    | keyRejected _ _ _ pc => exact (pcOffsetsDistinct base 0x3c8 0x494 (by decide) (auth.symm.trans pc)).elim
    | valueMissing _ _ _ _ pc => exact (pcOffsetsDistinct base 0x3c8 0x494 (by decide) (auth.symm.trans pc)).elim
    | valueProcessed prepared _ _ _ _ _ effects =>
      by_cases rejected : pairContinuedRejected base prepared
      · have pc : final.pc = base + 0x494 := by simpa only [if_pos rejected] using effects.pc
        exact (pcOffsetsDistinct base 0x3c8 0x494 (by decide) (auth.symm.trans pc)).elim
      · have pc : final.pc = base + 0x12c := by simpa only [if_neg rejected] using effects.pc
        exact (pcOffsetsDistinct base 0x3c8 0x12c (by decide) (auth.symm.trans pc)).elim
  | @next start prepared middle final k _ advance _ ih =>
    obtain ⟨_, _, present, setup, effects, continued⟩ := advance
    have previous : prepared.readReg64 .x27 = start.readReg64 .x27 :=
      setup.regs 27#5 (by decide) (by decide)
    have count : (middle.readReg64 .x27).toNat = (start.readReg64 .x27).toNat + 1 := by
      rw [effects.count continued, previous, BitVec.toNat_add]
      change ((start.readReg64 .x27).toNat + 1) % 2 ^ 64 = _
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt present.1) (by decide))
    rw [ih auth, count]
    omega

theorem PairExit.signatureRow {base target encoded table out stack off wire rows start t}
    (loan : PairLoan base target encoded table out stack)
    (after : PairExit base target encoded table out stack off wire rows start t) :
    t.mem.read64 (t.sp + 104#64) = start.mem.read64 (stack + 104#64) := by
  rw [after.sp]
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro j hj
  have long : Within (stack + 96#64) 16 (stack + 104#64 + BitVec.ofNat 64 j) := by
    refine ⟨8 + j, by omega, ?_⟩
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc stack 96#64 8#64]
    rfl
  apply after.untouched _ (loan.stackApart _ long)
  rintro ⟨i, hi, eq⟩
  have same : (8#64 + BitVec.ofNat 64 j) = BitVec.ofNat 64 i := by
    have atBase : (stack + 96#64) + (8#64 + BitVec.ofNat 64 j) =
        (stack + 96#64) + BitVec.ofNat 64 i := by
      rw [← BitVec.add_assoc, BitVec.add_assoc stack]
      exact eq
    by_contra different
    exact pcOffsetsDistinct (stack + 96#64) _ _ different atBase
  have values : 8 + j = i := by
    have hiBound : i < 2 ^ 64 := by omega
    have hjBound : 8 + j < 2 ^ 64 := by omega
    rw [← BitVec.ofNat_add] at same
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiBound, Nat.mod_eq_of_lt hjBound] using
      congrArg BitVec.toNat same
  omega

end Discv5.ENRDecode.ARM64
