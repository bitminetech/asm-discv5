import ImportedProofs.Discv5PacketDecode.ARM64.Length

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

set_option maxRecDepth 12000

def cmpImmediate (reg : Reg) (value : BitVec 12) : Instr :=
  .addSubImm .W64 .SUBS .xzr reg value false

def cmpRegister (left right : Reg) : Instr :=
  .addSubShift .W64 .SUBS .xzr left right .LSL 0

theorem cmp_reg_effect (s : State) (left right : Reg) :
    execute (cmpRegister left right) s = compareLength s (s.readReg64 left) (s.readReg64 right) := by
  change (s.setPState (AddWithCarry64 (s.readReg64 left) (~~~(s.readReg64 right <<< 0)) true).2).advancePC =
    compareLength s (s.readReg64 left) (s.readReg64 right)
  rw [BitVec.shiftLeft_zero]
  rfl

def compareExit (s : State) (left right : Addr) (target fallthrough : Addr) (taken : Prop) [Decidable taken] : State :=
  (s.setPState (compareFlags left right)).setPC (if taken then target else fallthrough)

def comparisonTrace (pc sp target : Addr) : List InstructionObservation :=
  [sequential pc sp, ⟨pc + 4#64, target, sp, sp, []⟩]

theorem compare_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {atCmp atBranch : Nat} {delta : Addr} {cmp : Instr} {cond : CondCode} {a b : Addr}
    {taken : Prop} [Decidable taken]
    (pc : s.pc = base + BitVec.ofNat 64 atCmp) (fit : atCmp + 4 < 2^64)
    (stepOffset : atBranch = atCmp + 4)
    (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (first : decodeAt (fun addr => program addr calls) atCmp = some cmp)
    (second : decodeAt (fun addr => program addr calls) atBranch = some (.bCond cond delta))
    (localCmp : Crypto.Poly1305.ARM64.localInstruction cmp = true)
    (localBranch : Crypto.Poly1305.ARM64.localInstruction (.bCond cond delta) = true)
    (effect : execute cmp s = compareLength s a b)
    (noAccess : dataAccesses cmp s = [])
    (condition : ConditionHolds cond (compareFlags a b) = decide taken) :
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events
      (compareExit s a b (base + BitVec.ofNat 64 atBranch + delta)
        (base + BitVec.ofNat 64 (atBranch + 4)) taken) ∧ events.length = 2 ∧ events = comparisonTrace s.pc s.sp
        (if taken then base + BitVec.ofNat 64 atBranch + delta else base + BitVec.ofNat 64 (atBranch + 4)) := by
  let t := compareLength s a b
  have firstRun := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE)
    pc (by omega) first code (.localStep localCmp) live (by rw [effect]; exact live)
  rw [effect] at firstRun
  have pcT : t.pc = base + BitVec.ofNat 64 atBranch := by
    change s.pc + 4#64 = _
    rw [pc, stepOffset, BitVec.ofNat_add, BitVec.add_assoc]
  have next : execute (.bCond cond delta) t =
      compareExit s a b (base + BitVec.ofNat 64 atBranch + delta)
        (base + BitVec.ofNat 64 (atBranch + 4)) taken := by
    change (if ConditionHolds cond (compareFlags a b) then t.setPC (t.pc + delta) else t.advancePC) = _
    rw [condition]
    unfold compareExit
    by_cases branch : taken
    · rw [if_pos branch, decide_eq_true branch, if_pos rfl]
      rw [pcT]
      rfl
    · rw [if_neg branch, decide_eq_false branch, if_neg Bool.false_ne_true]
      have advance : t.pc + 4#64 = base + BitVec.ofNat 64 (atBranch + 4) := by
        rw [pcT, BitVec.ofNat_add, BitVec.add_assoc]
      change t.setPC (t.pc + 4#64) = _
      rw [advance]
      rfl
  have secondRun := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE)
    pcT (by omega) second (firstRun.keeps_code code) (.localStep localBranch) (show t.status = .Running from live)
    (by rw [next]; exact live)
  rw [next] at secondRun
  refine ⟨_, firstRun.append secondRun, rfl, ?_⟩
  unfold instructionObservation comparisonTrace sequential
  change ([
    ⟨s.pc, (execute cmp s).pc, s.sp, (execute cmp s).sp, dataAccesses cmp s⟩,
    ⟨t.pc, (execute (.bCond cond delta) t).pc, t.sp, (execute (.bCond cond delta) t).sp, []⟩] : List InstructionObservation) = _
  rw [effect, next, noAccess]
  rfl

theorem comparison_eq (a b : Addr) : ConditionHolds .EQ (compareFlags a b) = decide (a = b) := compare_zero a b

theorem comparison_ne (a b : Addr) : ConditionHolds .NE (compareFlags a b) = decide (a ≠ b) := by
  change (!(compareFlags a b).z) = _
  rw [compare_zero]
  simp

theorem comparison_lo (a b : Addr) : ConditionHolds .CC (compareFlags a b) = decide (a.toNat < b.toNat) := by
  change (!(compareFlags a b).c) = _
  rw [Discv5.Model.Closer.ARM64.compare_carry]
  by_cases h : a.toNat < b.toNat
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_gt h]

theorem comparison_hi (a b : Addr) : ConditionHolds .HI (compareFlags a b) = decide (b.toNat < a.toNat) := by
  change ((compareFlags a b).c && !(compareFlags a b).z) = _
  rw [Discv5.Model.Closer.ARM64.compare_carry, compare_zero]
  by_cases h : b.toNat < a.toNat
  · have ne : a ≠ b := fun e => by rw [e] at h; omega
    simp [Nat.le_of_lt h, ne, h]
  · by_cases same : a = b
    · simp [same]
    · have ne : a.toNat ≠ b.toNat := fun e => same (BitVec.eq_of_toNat_eq e)
      have below : ¬ b.toNat ≤ a.toNat := by omega
      simp [below, h]

end Discv5.PacketDecode.ARM64
