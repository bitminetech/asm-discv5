import ImportedProofs.Discv5ENRDecode.ARM64PairIteration

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def PairCursorAdvanced (base : BitVec 64) (s prepared t : State) : Prop :=
  (s.readReg64 .x25).toNat < (s.readReg64 .x24).toNat ∧ pairKeyAccepted s ∧ pairValuePresent s ∧ PairValueSetup s prepared ∧
    PairContinueResult base prepared t ∧ ¬ pairContinuedRejected base prepared

inductive PairScanResult (base : BitVec 64) (invariant : State → Prop) : State → Nat → State → Prop where
  | stop {s t : State} : invariant s → PairIterationResult base s t →
      (t.pc = base + 0x3c8 ∨ t.pc = base + 0x494) → PairScanResult base invariant s 0 t
  | next {s prepared middle out : State} {n : Nat} :
      invariant s → PairCursorAdvanced base s prepared middle →
      PairScanResult base invariant middle n out → PairScanResult base invariant s (n + 1) out

theorem runPairScan {base : BitVec 64} {target : Callee → BitVec 64} {initial : State}
    {copyImm : BitVec 26} {loadImm : PortSlot → BitVec 26} (invariant : State → Prop)
    (inv : invariant initial) (pc : initial.pc = base + 0x12c)
    (access : ∀ s, invariant s → s.status = .Running ∧ (program base target).CodeLoaded s.mem ∧
      s.readReg64 .x0 = 4 ∧ PairIterationAccess base target s)
    (advance : ∀ s prepared t, invariant s → PairCursorAdvanced base s prepared t → invariant t)
    (copyDisp : target .copy - (base + 0x3a4) = copyImm.signExtend 64 <<< 2)
    (loadDisp : ∀ slot : PortSlot,
      target .loadBE - (base + BitVec.ofNat 64 (4 * slot.callSite)) = (loadImm slot).signExtend 64 <<< 2) :
    ∃ t n, Steps (program base target) initial t ∧ PairScanResult base invariant initial n t ∧
      n ≤ 128 - (initial.readReg64 .x27).toNat := by
  obtain ⟨live, loaded, code, ready⟩ := access initial inv
  obtain ⟨s, ran, next⟩ := pairIteration pc live loaded code ready copyDisp loadDisp
  cases next with
  | exhausted _ done gate =>
    have atAuth : s.pc = base + 0x3c8 := by simp [gate, pairBoundary, done]
    exact ⟨s, 0, ran, .stop inv (.exhausted s done gate) (.inl atAuth), Nat.zero_le _⟩
  | keyRejected _ active bad reject memory sp running status =>
    exact ⟨s, 0, ran, .stop inv (.keyRejected s active bad reject memory sp running status) (.inr reject), Nat.zero_le _⟩
  | valueMissing _ active key bad reject memory sp running status =>
    exact ⟨s, 0, ran, .stop inv (.valueMissing s active key bad reject memory sp running status) (.inr reject), Nat.zero_le _⟩
  | valueProcessed prepared _ active key present setup result =>
    by_cases rejected : pairContinuedRejected base prepared
    · have atReject : s.pc = base + 0x494 := by simpa only [if_pos rejected] using result.pc
      exact ⟨s, 0, ran, .stop inv (.valueProcessed prepared s active key present setup result) (.inr atReject), Nat.zero_le _⟩
    · have advanced : PairCursorAdvanced base initial prepared s := ⟨active, key, present, setup, result, rejected⟩
      have loopPC : s.pc = base + 0x12c := by simpa only [if_neg rejected] using result.pc
      have count : (s.readReg64 .x27).toNat = (initial.readReg64 .x27).toNat + 1 := by
        have before := setup.regs 27#5 (by decide) (by decide)
        rw [result.count rejected, before, BitVec.toNat_add]
        change ((initial.readReg64 .x27).toNat + 1) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt present.1) (by decide))
      obtain ⟨out, n, more, steps, limit⟩ := runPairScan invariant
        (advance initial prepared s inv advanced) loopPC access advance copyDisp loadDisp
      have room : (initial.readReg64 .x27).toNat < 128 := present.1
      exact ⟨out, n + 1, appendSteps ran more, .next inv advanced steps, by rw [count] at limit; omega⟩
termination_by 128 - (initial.readReg64 .x27).toNat
decreasing_by
  rw [count]
  exact Nat.sub_lt_sub_left present.1 (Nat.lt_succ_self _)

theorem PairScanResult.terminal {base : BitVec 64} {inv : State → Prop}
    {s t : State} {n : Nat} (ran : PairScanResult base inv s n t) :
    t.pc = base + 0x3c8 ∨ t.pc = base + 0x494 := by
  induction ran with
  | stop _ _ terminal => exact terminal
  | next _ _ _ ih => exact ih

end Discv5.ENRDecode.ARM64
