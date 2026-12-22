import ImportedProofs.Secp256k1Sign.StepRemainingARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

structure Same (s t : State) : Prop extends Kept s t where
  room : t.readReg64 .x9 = s.readReg64 .x9
  length : t.readReg64 .x10 = s.readReg64 .x10

theorem alignment_effect (s : State) (base : Word) (pc : s.pc = base+124) :
    let t := runDecoded alignCode s
    t.pc = base + (if s.readReg64 .x10 &&& 7 ≠ 0 then 680 else 132) ∧ Same s t := by
  let u := runDecoded [.logicalImm .W64 .ANDS .xzr .x10 7] s
  have cond : ConditionHolds .NE u.pstate = decide (s.readReg64 .x10 &&& 7 ≠ 0) := by
    change (!((s.readReg64 .x10 &&& 7) == 0#64)) = _
    apply Bool.eq_iff_iff.mpr
    simp
  change (let t := if ConditionHolds .NE u.pstate then u.setPC (u.pc + 552) else u.advancePC
          t.pc = _ ∧ Same s t)
  rw [cond]
  split <;> simp_all only [decide_eq_true_eq,not_not,ne_eq]
  all_goals
    refine ⟨?_,⟨⟨rfl,rfl,rfl,fun _ _ => rfl,rfl⟩,rfl,rfl⟩⟩
    have upc : u.pc = base+128 := by change s.pc + 4 = _; rw [pc,BitVec.add_assoc]; rfl
    simp [State.setPC,State.advancePC,upc,BitVec.add_assoc]

theorem bound_effect (s : State) (base : Word) (pc : s.pc = base+132) :
    let t := runDecoded boundCode s
    t.pc = base + (if s.readReg64 .x9 < s.readReg64 .x10 then 680 else 140) ∧ Same s t := by
  unfold boundCode
  rw [show runDecoded [.addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0,.bCond .HI 544] s = _
    from test_reg s .above .x10 .x9 544]
  dsimp only
  refine ⟨?_,⟨⟨rfl,rfl,rfl,fun _ _ => rfl,rfl⟩,rfl,rfl⟩⟩
  simp [tested,Test.taken,State.setPC,pc,BitVec.lt_def]
  split <;> rw [BitVec.add_assoc] <;> rfl

def kindWord (s : State) := s.mem.read64 (position s+8)

theorem kind_effect (s : State) (base : Word) (pc : s.pc = base+140)
    (read : s.mem.canRead (position s+8) 8 = true) :
    let t := runDecoded kindCode s
    t.pc = base+144 ∧ t.readReg64 .x11 = kindWord s ∧ Same s t := by
  have ldr : runDecoded kindCode s = (s.writeReg64 .x11 (kindWord s)).advancePC :=
    read_word s 11 24 8 (by decide) read
  rw [ldr]
  refine ⟨?_,rfl,⟨⟨rfl,rfl,rfl,fun r hr => ?_,rfl⟩,rfl,rfl⟩⟩
  · change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl
  · have h11 : r ≠ 11#5 := by bv_omega
    simp [State.advancePC,State.writeReg64,State.readReg64,RegFile.write,RegFile.read,h11]

end Discv5.Step.ARM64
