import Proofs.Discv5EntrySetARM64Compare

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)

private theorem load_other (s : State) (dst other : BitVec 5) (p : Address) (diff : other ≠ dst) :
    (loadFinished s dst p).readReg64 (.gpr other) = s.readReg64 (.gpr other) := by
  by_cases write : dst = 31#5 <;>
    simp [loadFinished, State.advancePC, State.readReg64, State.writeReg64,
      RegFile.write, RegFile.read, write, diff]

private theorem load_exact32 (s : State) (dst : BitVec 5) (p : Address) (gpr : dst ≠ 31#5) :
    (loadFinished s dst p).readReg32 (.gpr dst) = (s.mem.read8 p).zeroExtend 32 := by
  simp [loadFinished, State.advancePC, State.readReg32, State.readReg64,
    State.writeReg64, RegFile.write, RegFile.read, gpr, BitVec.setWidth_setWidth_of_le]

def byteLeft (s : State) : Address := s.readReg64 (.gpr 12) + s.readReg64 (.gpr 13)
def byteRight (s : State) : Address := s.readReg64 (.gpr 20) + s.readReg64 (.gpr 13)

def byteCompareTarget (a b : BitVec 8) : Site :=
  if a < b then 36 else if b < a then 41 else 32

def byteCompareEvents (base : Address) (a b : Address) (x y : BitVec 8) : List Event :=
  [.caller ⟨sitePC base 27, some (a, 1), none⟩,
   .caller ⟨sitePC base 28, some (b, 1), none⟩,
   .caller ⟨sitePC base 29, none, none⟩,
   .caller ⟨sitePC base 30, none, none⟩] ++
   (if x < y then [] else [.caller ⟨sitePC base 31, none, none⟩])

/-- With one admissible byte in each key, the two indexed loads and unsigned
comparison retire at the smaller, larger, or equal continuation exactly. -/
theorem compare_bytes {initial s : State} (entry : Entry initial)
    (loaded : ImageLoaded initial.pc s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC initial.pc 27)
    (readLeft : s.mem.canRead (byteLeft s) 1 = true)
    (readRight : s.mem.canRead (byteRight s) 1 = true) :
    let x := s.mem.read8 (byteLeft s)
    let y := s.mem.read8 (byteRight s)
    let u := loadFinished s 14 (byteLeft s)
    let v := loadFinished u 15 (byteRight s)
    let flags := flags32 (x.zeroExtend 32) (y.zeroExtend 32)
    let w := (v.setPState flags).setPC (sitePC initial.pc (byteCompareTarget x y))
    Replay initial.pc (continuation initial) s (byteCompareEvents initial.pc (byteLeft s) (byteRight s) x y) w := by
  let x := s.mem.read8 (byteLeft s)
  let y := s.mem.read8 (byteRight s)
  let u := loadFinished s 14 (byteLeft s)
  let v := loadFinished u 15 (byteRight s)
  let flags := flags32 (x.zeroExtend 32) (y.zeroExtend 32)
  let compared := (v.setPState flags).setPC (sitePC initial.pc 30)
  have firstEffect : (program initial.pc).evalInst instructions[27]! s = u :=
    eval_byte_index s 14 12 13 readLeft
  have first := retire_body entry 27 loaded running pc firstEffect
  change Replay initial.pc (continuation initial) s [.caller ⟨s.pc, some ((evalAddrMode s
    (.RegOffset (.gpr 12) (.gpr 13) .UXTX 0)).1, 1), none⟩] u at first
  have firstAddr : (evalAddrMode s (.RegOffset (.gpr 12) (.gpr 13) .UXTX 0)).1 = byteLeft s := by
    simp [evalAddrMode, extendVal, byteLeft]
  rw [pc, firstAddr] at first
  have at28 : u.pc = sitePC initial.pc 28 := by
    change s.pc + 4 = _
    rw [pc, site_add initial.pc 27 28 4 (by decide)]
  have rightAddress : byteRight u = byteRight s := by
    unfold byteRight
    rw [show u.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) from load_other s 14 20 _ (by decide),
      show u.readReg64 (.gpr 13) = s.readReg64 (.gpr 13) from load_other s 14 13 _ (by decide)]
  have rightGrant : u.mem.canRead (byteRight u) 1 = true := by
    rw [rightAddress]
    exact readRight
  have secondEffect : (program initial.pc).evalInst instructions[28]! u = v := by
    change execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr 15) (.RegOffset (.gpr 20) (.gpr 13) .UXTX 0)) u = _
    rw [eval_byte_index u 15 20 13 rightGrant]
    change loadFinished u 15 (byteRight u) = v
    rw [rightAddress]
  have second := retire_body (current := u) entry 28 loaded running at28 secondEffect
  change Replay initial.pc (continuation initial) u [.caller ⟨u.pc, some ((evalAddrMode u
    (.RegOffset (.gpr 20) (.gpr 13) .UXTX 0)).1, 1), none⟩] v at second
  have secondAddr : (evalAddrMode u (.RegOffset (.gpr 20) (.gpr 13) .UXTX 0)).1 = byteRight s := by
    change _ = _
    simpa [evalAddrMode, extendVal, byteRight] using rightAddress
  rw [at28, secondAddr] at second
  have at29 : v.pc = sitePC initial.pc 29 := by
    change u.pc + 4 = _
    rw [at28, site_add initial.pc 28 29 4 (by decide)]
  have leftValue : v.readReg32 (.gpr 14) = x.zeroExtend 32 := by
    have eq := load_other u 15 14 (byteRight s) (by decide)
    change (v.readReg64 (.gpr 14)).truncate 32 = _
    rw [eq]
    exact load_exact32 s 14 _ (by decide)
  have rightValue : v.readReg32 (.gpr 15) = y.zeroExtend 32 :=
    load_exact32 u 15 _ (by decide)
  have cmpEffect : (program initial.pc).evalInst instructions[29]! v = compared := by
    change execInstWithSvc noSyscalls (.addSubShift .W32 .SUBS .xzr (.gpr 14) (.gpr 15) .LSL 0) v = _
    rw [eval_byte_compare, leftValue, rightValue]
    change (v.setPState flags).setPC (v.pc + 4) = _
    rw [at29, site_add initial.pc 29 30 4 (by decide)]
  have cmp := retire_body (current := v) entry 29 loaded running at29 cmpEffect
  change Replay initial.pc (continuation initial) v [.caller ⟨v.pc, none, none⟩] compared at cmp
  rw [at29] at cmp
  have low := retire_branch entry loaded running 30 36 31 (s := initial) (u := compared) rfl .CC 24 rfl
    (site_add _ 30 36 24 (by decide)) (site_add _ 30 31 4 (by decide))
  have widen (b : BitVec 8) : (b.zeroExtend 32).toNat = b.toNat := by
    have small := b.isLt
    rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  have cf : compared.pstate.c = decide (y ≤ x) := by
    change (flags32 (x.zeroExtend 32) (y.zeroExtend 32)).c = _
    rw [flags32_carry]
    simp only [BitVec.le_def, widen]
  have zf : compared.pstate.z = decide (x = y) := by
    change (flags32 (x.zeroExtend 32) (y.zeroExtend 32)).z = _
    rw [flags32_zero]
    simp only [← BitVec.toNat_inj, widen]
  change Replay initial.pc (continuation initial) s
    (byteCompareEvents initial.pc (byteLeft s) (byteRight s) x y)
    (compared.setPC (sitePC initial.pc (byteCompareTarget x y)))
  by_cases isLow : x < y
  · have jump : ConditionHolds .CC compared.pstate = true := by
      simpa [ConditionHolds, cf, BitVec.not_le] using isLow
    rw [jump] at low
    simpa only [byteCompareEvents, byteCompareTarget, if_pos isLow, if_true, List.cons_append, List.nil_append, List.append_nil] using
      first.append (second.append (cmp.append low))
  · have noJump : ConditionHolds .CC compared.pstate = false := by
      simpa [ConditionHolds, cf, BitVec.not_le] using isLow
    rw [noJump] at low
    let atHigh := compared.setPC (sitePC initial.pc 31)
    change Replay initial.pc (continuation initial) compared _ atHigh at low
    have high := retire_branch entry loaded running 31 41 32 (s := initial) (u := atHigh) rfl .HI 40 rfl
      (site_add _ 31 41 40 (by decide)) (site_add _ 31 32 4 (by decide))
    have jumpHigh : ConditionHolds .HI atHigh.pstate = decide (y < x) := by
      change (compared.pstate.c && !compared.pstate.z) = _
      rw [cf, zf]
      by_cases greater : y < x
      · have le : y ≤ x := by
          rw [BitVec.le_def]
          exact Nat.le_of_lt greater
        have diff : x ≠ y := by
          intro eq
          have nat : y.toNat < x.toNat := greater
          rw [eq] at nat
          omega
        simp [greater, le, diff]
      · by_cases le : y ≤ x
        · have same : x = y := by
            apply BitVec.eq_of_toNat_eq
            change ¬ y.toNat < x.toNat at greater
            change y.toNat ≤ x.toNat at le
            omega
          simp [same]
        · simp [greater, le]
    rw [jumpHigh] at high
    simpa only [byteCompareEvents, byteCompareTarget, if_neg isLow, decide_eq_true_eq, List.cons_append,
      List.nil_append, State.setPC, atHigh] using first.append (second.append (cmp.append (low.append high)))

end Discv5.EntrySet.ARM64
