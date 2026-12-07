import Proofs.Discv5ENRTextDecodeRISCV64ValidateLoopPlatform

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement virtualMemory)
open Discv5.Bucket.RISCV64 (stack stackPointer)

def originalBody (p : Placement) (s : Machine) (input : Address) :=
  (textBytes p s input).drop 4

def originalBodyPtr (p : Placement) (s : Machine) (input : Address) :=
  textOffset p s input + input + 4#64

def originalBodyLength (p : Placement) (s : Machine) (input : Address) :=
  BitVec.ofNat 64 ((countWord p s input).toNat - 4)

theorem body_length_numeric (p : Placement) (s : Machine) (input : Address) :
    (originalBody p s input).length = (countWord p s input).toNat - 4 := by
  simp only [originalBody,textBytes,List.length_drop,List.length_ofFn]

theorem body_snapshot (p : Placement) (s : Machine) (input : Address) :
    SliceBytes p s (originalBodyPtr p s input) 0 (originalBody p s input) := by
  intro i fit
  have index : (originalBodyPtr p s input) + BitVec.ofNat 64 (0 + i) =
      textOffset p s input + input + BitVec.ofNat 64 (4 + i) := by
    unfold originalBodyPtr
    rw [Nat.zero_add,BitVec.add_assoc,show 4#64 = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
  rw [index]
  unfold originalBody textBytes
  rw [List.getElem_drop,List.getElem_ofFn]
  rfl

private theorem body_start_registers (t : Machine) (base text length : Address)
    :
    GPR.x9.get (afterBodyCheck t base text length) = some (text+4#64) ∧
      GPR.x19.get (afterBodyCheck t base text length) = some (length-4#64) := by
  let a := bodyPointer t base text
  let b := bodyCount t base text length
  let c := bodyResidue t base text length
  let d := bodyLiteral t base text length
  have ptrA : GPR.x9.get a = some (text+4#64) := linear_get_same t .x9 _ _ (by decide)
  have ptrB : GPR.x9.get b = some (text+4#64) :=
    (linear_get_other a .x19 .x9 _ _ (by decide)).trans ptrA
  have ptrC : GPR.x9.get c = some (text+4#64) :=
    (linear_get_other b .x5 .x9 _ _ (by decide)).trans ptrB
  have ptrD : GPR.x9.get d = some (text+4#64) :=
    (linear_get_other c .x17 .x9 _ _ (by decide)).trans ptrC
  have lenB : GPR.x19.get b = some (length-4#64) := linear_get_same a .x19 _ _ (by decide)
  have lenC : GPR.x19.get c = some (length-4#64) :=
    (linear_get_other b .x5 .x19 _ _ (by decide)).trans lenB
  have lenD : GPR.x19.get d = some (length-4#64) :=
    (linear_get_other c .x17 .x19 _ _ (by decide)).trans lenC
  unfold afterBodyCheck
  split <;> simp only [GPR.get_pc,GPR.get_next] <;> exact ⟨ptrD,lenD⟩

theorem scan_initial_state {p : Placement} {s : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output)
    (enough : 4 ≤ (countWord p (spilled p s base 13) input).toNat) :
    AtValidation (firstScan p s base input output) base 0 (originalBodyLength p s input)
      (originalBodyPtr p s input) := by
  let t := spilled p s base 13
  let text := inputAddress p t base input output
  let length := countWord p t input
  have frame := spill_frame p s base output 13 (by decide)
  have ⟨count,offset⟩ := platform.inputWords frame
  have inputAddr : text = textOffset p s input + input := by
    unfold text inputAddress
    rw [entered_offset (p:=p) (s:=t) (base:=base) (input:=input) (output:=output),offset]
  have ⟨ptr,n⟩ := body_start_registers (checkedPrefix p t base input output 4) base text length
  have bodyCount : length-4#64 = originalBodyLength p s input := by
    apply BitVec.eq_of_toNat_eq
    have lengthBound := (countWord p s input).isLt
    unfold length originalBodyLength
    rw [count,BitVec.toNat_sub_of_le (show 4#64 ≤ countWord p s input from by
      change 4 ≤ (countWord p s input).toNat
      rw [← count]
      exact enough)]
    change (countWord p s input).toNat - 4 = ((countWord p s input).toNat - 4) % 2^64
    omega
  have readySp : GPR.x6.get (firstScan p s base input output) = some 0 :=
    linear_get_same (checkedBody p t base input output) .x6 0 (base+114#64) (by decide)
  refine ⟨read_put _ _ _,readySp,?_,?_⟩
  · exact ((linear_get_other (checkedBody p t base input output) .x6 .x19 0 (base+114#64) (by decide)).trans n).trans (congrArg some bodyCount)
  · exact ((linear_get_other (checkedBody p t base input output) .x6 .x9 0 (base+114#64) (by decide)).trans ptr).trans
      (congrArg some (congrArg (fun addr => addr+4#64) inputAddr))

end Discv5.ENRTextDecode.RISCV64
