import Proofs.Discv5ActionARM64Emit

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed saveOrder)

private theorem unequal_above (r : BitVec 5) (i : Nat) (low : r.toNat < 19) (bound : 19 ≤ i ∧ i < 32) :
    r ≠ BitVec.ofNat 5 i := by
  intro equal
  have number := congrArg BitVec.toNat equal
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^5 by omega)] at number
  omega

def UnmodifiedScratch (s t : State) : Prop := ∀ r : BitVec 5,
  r.toNat < 19 → r ≠ 0#5 → r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

theorem preparation_regs (s : State) : UnmodifiedScratch s (afterCapacity s) := by
  intro r low h0 h1 h9 h10
  have h19 := unequal_above r 19 low (by decide)
  have h20 := unequal_above r 20 low (by decide)
  have h21 := unequal_above r 21 low (by decide)
  have h28 := unequal_above r 28 low (by decide)
  have h29 := unequal_above r 29 low (by decide)
  simp only [afterCapacity, preparation, pushed, State.setPC, State.setMem, State.setPState,
    State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  simp [h0, h9, h10, h19, h20, h21, h28, h29]

theorem callee_regs (s : State) : UnmodifiedScratch s (calleeEntry s) := by
  intro r low h0 h1 h9 h10
  have h22 := unequal_above r 22 low (by decide)
  have h30 := unequal_above r 30 low (by decide)
  have unchanged : (calleeEntry s).regs.read r = (afterCapacity s).regs.read r := by
    simp only [calleeEntry, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write]
    simp [h0, h1, h9, h22, h30]
  exact (congrArg (fun v => if r == 31#5 then 0#64 else v) unchanged).trans
    (preparation_regs s r low h0 h1 h9 h10)

theorem emitted_regs {s t : State} (preserved : Discv5.Zero.ARM64.kept t = Discv5.Zero.ARM64.kept (calleeEntry s)) :
    UnmodifiedScratch s (emitted s t) := by
  intro r low h0 h1 h9 h10
  have unchanged : (emitted s t).regs.read r = t.regs.read r := by
    simp [emitted, writeAt, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, h0]
  exact (congrArg (fun v => if r == 31#5 then 0#64 else v) unchanged).trans
    ((zero_kept_gpr preserved r h0 h1).trans (callee_regs s r low h0 h1 h9 h10))

theorem returned_regs {s t : State} (before : UnmodifiedScratch s t) (r : BitVec 5)
    (h0 : r ≠ 0#5) (h1 : r ≠ 1#5) (h9 : r ≠ 9#5) (h10 : r ≠ 10#5) :
    (returned s t).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  by_cases low : r.toNat < 19
  · have avoid (n : Nat) (fits : 19 ≤ n ∧ n < 32) : r ≠ BitVec.ofNat 5 n := unequal_above r n low fits
    have same : (returned s t).regs.read r = t.regs.read r := by
      simp only [returned, returnRegs, restored, saveOrder, State.setPC, State.writeReg64, RegFile.read, RegFile.write]
      simp [avoid 19 (by decide), avoid 20 (by decide), avoid 21 (by decide), avoid 22 (by decide),
        avoid 23 (by decide), avoid 24 (by decide), avoid 25 (by decide), avoid 26 (by decide),
        avoid 27 (by decide), avoid 28 (by decide), avoid 29 (by decide), avoid 30 (by decide)]
    exact (congrArg (fun v => if r == 31#5 then 0#64 else v) same).trans (before r low h0 h1 h9 h10)
  · have high := r.isLt
    have list : r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨
        r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 ∨ r = 31#5 := by
      repeat rw [← BitVec.toNat_inj]
      change r.toNat = 19 ∨ r.toNat = 20 ∨ r.toNat = 21 ∨ r.toNat = 22 ∨ r.toNat = 23 ∨
        r.toNat = 24 ∨ r.toNat = 25 ∨ r.toNat = 26 ∨ r.toNat = 27 ∨ r.toNat = 28 ∨
        r.toNat = 29 ∨ r.toNat = 30 ∨ r.toNat = 31
      omega
    rcases list with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def SameAmbient (s t : State) : Prop := t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab

theorem preparation_ambient (s : State) : SameAmbient s (afterCapacity s) := ⟨rfl, rfl⟩

theorem emitted_ambient {s t : State} (preserved : Discv5.Zero.ARM64.kept t = Discv5.Zero.ARM64.kept (calleeEntry s)) :
    SameAmbient s (emitted s t) := by
  have tls := congrArg State.tpidrEl0 preserved
  have symbols := congrArg State.symtab preserved
  exact ⟨tls, symbols⟩

theorem returned_ambient {s t : State} (frame : SameAmbient s t) : SameAmbient s (returned s t) := frame

end Discv5.Action.ARM64
