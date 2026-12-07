import Proofs.Discv5ENRTextDecodeRISCV64Body

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)

private theorem branch_mem (s : Machine) (fall dest : Address) (test : Prop) [Decidable test] :
    (let staged := put s .nextPC fall
      if test then put (put staged .nextPC dest) .PC dest else put staged .PC fall).mem = s.mem := by
  dsimp only
  split <;> rfl

private theorem branch_status (s : Machine) (fall dest : Address) (test : Prop) [Decidable test] :
    GPR.x10.get (let staged := put s .nextPC fall
      if test then put (put staged .nextPC dest) .PC dest else put staged .PC fall) = GPR.x10.get s := by
  dsimp only
  split <;> simp only [GPR.get_pc,GPR.get_next]

theorem ingress_status (p : Placement) (s : Machine) (base input output : Address) :
    GPR.x10.get (afterCountBranch p s base input output) = some 5 := by
  have st : GPR.x10.get (afterInvalid s base input output) = some 5 :=
    linear_get_same (afterInputPtr s base input output) .x10 5 (base+34#64) (by decide)
  have count : GPR.x10.get (afterTextCount p s base input output) = some 5 :=
    (linear_get_other (afterInvalid s base input output) .x19 .x10 (countWord p s input) (base+38#64) (by decide)).trans st
  have limit : GPR.x10.get (afterMinimum p s base input output) = some 5 :=
    (linear_get_other (afterTextCount p s base input output) .x17 .x10 4 (base+40#64) (by decide)).trans count
  unfold afterCountBranch
  split <;> simp only [GPR.get_pc,GPR.get_next] <;> exact limit

theorem ingress_mem (p : Placement) (s : Machine) (base input output : Address) :
    (afterCountBranch p s base input output).mem = s.mem := by
  have m1 : (afterOutputPtr s base output).mem = s.mem := linear_memory s .x18 output (base+30#64)
  have m2 : (afterInputPtr s base input output).mem = (afterOutputPtr s base output).mem :=
    linear_memory (afterOutputPtr s base output) .x5 input (base+32#64)
  have m3 : (afterInvalid s base input output).mem = (afterInputPtr s base input output).mem :=
    linear_memory (afterInputPtr s base input output) .x10 5 (base+34#64)
  have m4 : (afterTextCount p s base input output).mem = (afterInvalid s base input output).mem :=
    linear_memory (afterInvalid s base input output) .x19 (countWord p s input) (base+38#64)
  have m5 : (afterMinimum p s base input output).mem = (afterTextCount p s base input output).mem :=
    linear_memory (afterTextCount p s base input output) .x17 4 (base+40#64)
  have m6 : (afterCountBranch p s base input output).mem = (afterMinimum p s base input output).mem :=
    branch_mem (afterMinimum p s base input output) (base+44#64) (base+326#64) ((countWord p s input).toNat < 4)
  exact m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))

theorem ingress_pc (p : Placement) (s : Machine) (base input output : Address) :
    (afterCountBranch p s base input output).regs.get? .PC =
      some (if (countWord p s input).toNat < 4 then base+326#64 else base+44#64) := by
  unfold afterCountBranch
  split <;> simp only [*] <;> exact read_put _ _ _

theorem offset_frame (s : Machine) (base descriptor off : Address) :
    (afterTextAddress s base descriptor off).mem = s.mem ∧
      GPR.x10.get (afterTextAddress s base descriptor off) = GPR.x10.get s := by
  have m1 := linear_memory s .x9 off (base+48#64)
  have m2 := linear_memory (afterOffset s base off) .x9 (off+descriptor) (base+50#64)
  have r1 := linear_get_other s .x9 .x10 off (base+48#64) (by decide)
  have r2 := linear_get_other (afterOffset s base off) .x9 .x10 (off+descriptor) (base+50#64) (by decide)
  exact ⟨m2.trans m1,r2.trans r1⟩

theorem prefix_keeps_status (p : Placement) (s : Machine) (base text : Address) (n : Nat) :
    GPR.x10.get (prefixChecked p s base text n) = GPR.x10.get s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixChecked]
    let current := prefixChecked p s base text n
    let byte := octet p s text n
    have r1 : GPR.x10.get (afterPrefixLoad current base n byte) = GPR.x10.get current :=
      linear_get_other current .x6 .x10 _ _ (by decide)
    have r2 : GPR.x10.get (afterPrefixConstant current base n byte) = GPR.x10.get current :=
      (linear_get_other (afterPrefixLoad current base n byte) .x17 .x10 _ _ (by decide)).trans r1
    unfold afterPrefixBranch
    split <;> simp only [GPR.get_next,GPR.get_pc] <;> exact r2.trans ih

theorem body_frame (s : Machine) (base text length : Address) :
    (afterBodyCheck s base text length).mem = s.mem ∧
      GPR.x10.get (afterBodyCheck s base text length) = GPR.x10.get s := by
  let a := bodyPointer s base text
  let b := bodyCount s base text length
  let c := bodyResidue s base text length
  have m1 : a.mem = s.mem := linear_memory s .x9 (text+4#64) (base+100#64)
  have m2 : b.mem = a.mem := linear_memory a .x19 (length-4#64) (base+102#64)
  have m3 : c.mem = b.mem := linear_memory b .x5 ((length-4#64) &&& 3#64) (base+106#64)
  have m4 : (bodyLiteral s base text length).mem = c.mem := linear_memory c .x17 1 (base+108#64)
  have r1 : GPR.x10.get a = GPR.x10.get s :=
    linear_get_other s .x9 .x10 (text+4#64) (base+100#64) (by decide)
  have r2 : GPR.x10.get b = GPR.x10.get a :=
    linear_get_other a .x19 .x10 (length-4#64) (base+102#64) (by decide)
  have r3 : GPR.x10.get c = GPR.x10.get b :=
    linear_get_other b .x5 .x10 ((length-4#64) &&& 3#64) (base+106#64) (by decide)
  have r4 : GPR.x10.get (bodyLiteral s base text length) = GPR.x10.get c :=
    linear_get_other c .x17 .x10 1 (base+108#64) (by decide)
  have m5 : (afterBodyCheck s base text length).mem = (bodyLiteral s base text length).mem :=
    branch_mem (bodyLiteral s base text length) (base+112#64) (base+326#64) (((length-4#64) &&& 3#64) = 1#64)
  have r5 : GPR.x10.get (afterBodyCheck s base text length) = GPR.x10.get (bodyLiteral s base text length) :=
    branch_status (bodyLiteral s base text length) (base+112#64) (base+326#64) (((length-4#64) &&& 3#64) = 1#64)
  exact ⟨m5.trans (m4.trans (m3.trans (m2.trans m1))),r5.trans (r4.trans (r3.trans (r2.trans r1)))⟩

end Discv5.ENRTextDecode.RISCV64
