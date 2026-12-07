import Proofs.Discv5ENRTextDecodeRISCV64PrefixEnter
import Proofs.Discv5ENRTextDecodeRISCV64ValidateLoop

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

def bodyPointer (s : Machine) (base text : Address) :=
  linear s .x9 (text+4#64) (base+100#64)

def bodyCount (s : Machine) (base text length : Address) :=
  linear (bodyPointer s base text) .x19 (length-4#64) (base+102#64)

def bodyResidue (s : Machine) (base text length : Address) :=
  linear (bodyCount s base text length) .x5 ((length-4#64) &&& 3#64) (base+106#64)

def bodyLiteral (s : Machine) (base text length : Address) :=
  linear (bodyResidue s base text length) .x17 1 (base+108#64)

theorem body_residue_value (length : Address) (full : 4 ≤ length.toNat) :
    ((length-4#64) &&& 3#64) = 1#64 ↔ (length.toNat - 4) % 4 = 1 := by
  have sub : (length-4#64).toNat = length.toNat - 4 := by
    have hi := length.isLt
    rw [BitVec.toNat_sub]
    change (2^64 - 4 + length.toNat) % 2^64 = _
    omega
  have natVal : ((length-4#64) &&& 3#64).toNat = (length.toNat - 4) % 4 := by
    rw [BitVec.toNat_and,sub]
    exact Nat.and_two_pow_sub_one_eq_mod _ 2
  constructor
  · intro v
    exact natVal.symm.trans (congrArg BitVec.toNat v)
  · intro v
    apply BitVec.eq_of_toNat_eq
    exact natVal.trans v


def afterBodyCheck (s : Machine) (base text length : Address) :=
  let staged := put (bodyLiteral s base text length) .nextPC (base+112#64)
  if ((length-4#64) &&& 3#64) = 1#64 then
    put (put staged .nextPC (base+326#64)) .PC (base+326#64)
  else put staged .PC (base+112#64)

structure BodyGrant (p : Placement) (s : Machine) (base text length : Address) : Prop where
  start : Cursor p base 34 s
  textReg : GPR.x9.get s = some text
  lengthReg : GPR.x19.get s = some length
  count : ExecutionBoundary p (bodyPointer s base text) base
  residue : ExecutionBoundary p (bodyCount s base text length) base
  constant : ExecutionBoundary p (bodyResidue s base text length) base
  branch : ExecutionBoundary p (bodyLiteral s base text length) base
  aligned : Sail.BitVec.access (base+326#64) 0 = 0#1
  compressed : let stage := put (bodyLiteral s base text length) .nextPC (base+112#64)
    (currentlyEnabled .Ext_Zca).run stage = .ok true stage

def bodyCheckTrace (base : Address) : List PublicAccess :=
  pcEvents base [98,100,102,106,108]

theorem check_body_observed {p : Placement} {s : Machine} {base text length : Address}
    (h : BodyGrant p s base text length) :
    ObservedSteps base s (bodyCheckTrace base) (afterBodyCheck s base text length) := by
  have p34 : sitePC base 34 + BitVec.ofNat 64 (siteAt 34).encoding.width = base+100#64 := by
    change base + 98#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have first : (retireWithin base).run s = .ok true (bodyPointer s base text) := by
    have step := addi_at 34 .x9 .x9 4 text h.start rfl h.textReg
    dsimp only at step
    rw [p34] at step
    exact step
  let a := bodyPointer s base text
  have aPC : a.regs.get? .PC = some (sitePC base 35) := read_put _ _ _
  have length' : GPR.x19.get a = some length :=
    (linear_get_other _ _ _ _ _ (by decide)).trans h.lengthReg
  have p35 : sitePC base 35 + BitVec.ofNat 64 (siteAt 35).encoding.width = base+102#64 := by
    change base + 100#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have second : (retireWithin base).run a = .ok true (bodyCount s base text length) := by
    have step := addi_at 35 .x19 .x19 (-4#12) length ⟨h.count,aPC⟩ rfl length'
    have minus : length + (-4#12).signExtend 64 = length-4#64 := by
      rw [BitVec.sub_eq_add_neg]
      rfl
    dsimp only at step
    rw [p35,minus] at step
    exact step
  let b := bodyCount s base text length
  have bPC : b.regs.get? .PC = some (sitePC base 36) := read_put _ _ _
  have count : GPR.x19.get b = some (length-4#64) := linear_get_same _ _ _ _ (by decide)
  have p36 : sitePC base 36 + BitVec.ofNat 64 (siteAt 36).encoding.width = base+106#64 := by
    change base + 102#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have third : (retireWithin base).run b = .ok true (bodyResidue s base text length) := by
    have step := andi_at 36 .x19 .x5 3 (length-4#64) ⟨h.residue,bPC⟩ rfl count
    dsimp only at step
    rw [p36] at step
    exact step
  let c := bodyResidue s base text length
  have cPC : c.regs.get? .PC = some (sitePC base 37) := read_put _ _ _
  have p37 : sitePC base 37 + BitVec.ofNat 64 (siteAt 37).encoding.width = base+108#64 := by
    change base + 106#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fourth : (retireWithin base).run c = .ok true (bodyLiteral s base text length) := by
    have step := addi_at 37 .x0 .x17 1 0 ⟨h.constant,cPC⟩ rfl rfl
    dsimp only at step
    rw [p37] at step
    exact step
  let d := bodyLiteral s base text length
  have dPC : d.regs.get? .PC = some (sitePC base 38) := read_put _ _ _
  have residue : GPR.x5.get d = some ((length-4#64) &&& 3#64) :=
    (linear_get_other _ _ _ _ _ (by decide)).trans (linear_get_same _ _ _ _ (by decide))
  have one : GPR.x17.get d = some 1 := linear_get_same _ _ _ _ (by decide)
  have target : sitePC base 38 + (218#13).signExtend 64 = base+326#64 := by
    change base + 108#64 + 218#64 = _
    rw [BitVec.add_assoc]
    rfl
  have fall : sitePC base 38 + BitVec.ofNat 64 (siteAt 38).encoding.width = base+112#64 := by
    change base + 108#64 + 4#64 = _
    rw [BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (sitePC base 38 + (218#13).signExtend 64) 0 = 0#1 := by
    rw [target]
    exact h.aligned
  have fifth : (retireWithin base).run d = .ok true (afterBodyCheck s base text length) := by
    have step := branch_at 38 .equal .x5 .x17 (218#13) ((length-4#64) &&& 3#64) (1#64)
      ⟨h.branch,dPC⟩ rfl residue one aligned (by dsimp only; rw [fall]; exact h.compressed)
    dsimp only at step
    rw [target,fall] at step
    unfold afterBodyCheck
    by_cases invalid : ((length-4#64) &&& 3#64) = 1#64
    · have test := beq_iff_eq.mpr invalid
      rw [if_pos invalid]
      simpa only [Guard.test,test,if_true] using step
    · have test := Bool.eq_false_iff.mpr (fun yes => invalid (beq_iff_eq.mp yes))
      rw [if_neg invalid]
      simpa only [Guard.test,test,Bool.false_eq_true,if_false] using step
  have t1 := one_plain 34 h.start.ordinary h.start.pc first rfl
  have t2 := one_plain 35 h.count aPC second rfl
  have t3 := one_plain 36 h.residue bPC third rfl
  have t4 := one_plain 37 h.constant cPC fourth rfl
  have t5 := one_plain 38 h.branch dPC fifth rfl
  exact t1.append (t2.append (t3.append (t4.append t5)))

theorem check_body {p : Placement} {s : Machine} {base text length : Address}
    (h : BodyGrant p s base text length) :
    RunsFor base 5 s (afterBodyCheck s base text length) :=
  (check_body_observed h).monitored

theorem body_check_pc (s : Machine) (base text length : Address) (full : 4 ≤ length.toNat) :
    (afterBodyCheck s base text length).regs.get? .PC =
      some (if (length.toNat - 4) % 4 = 1 then base+326#64 else base+112#64) := by
  unfold afterBodyCheck
  dsimp only
  have criterion := body_residue_value length full
  by_cases invalid : (length.toNat - 4) % 4 = 1
  · rw [if_pos (criterion.mpr invalid),if_pos invalid]
    exact read_put _ _ _
  · have accepted : ¬ ((length-4#64) &&& 3#64) = 1#64 := fun h => invalid (criterion.mp h)
    rw [if_neg accepted,if_neg invalid]
    exact read_put _ _ _

theorem start_validation {p : Placement} {s : Machine} {base : Address}
    (entry : Cursor p base 39 s) :
    (retireWithin base).run s = .ok true (linear s .x6 0 (base+114#64)) := by
  have next : sitePC base 39 + BitVec.ofNat 64 (siteAt 39).encoding.width = base+114#64 := by
    change base + 112#64 + 2#64 = _
    rw [BitVec.add_assoc]
    rfl
  have step := addi_at 39 .x0 .x6 0 0 entry rfl rfl
  dsimp only at step
  rw [next] at step
  exact step

theorem start_validation_observed {p : Placement} {s : Machine} {base : Address}
    (entry : Cursor p base 39 s) :
    ObservedSteps base s [pcEvent base 112] (linear s .x6 0 (base+114#64)) :=
  one_plain 39 entry.ordinary entry.pc (start_validation entry) rfl

end Discv5.ENRTextDecode.RISCV64
