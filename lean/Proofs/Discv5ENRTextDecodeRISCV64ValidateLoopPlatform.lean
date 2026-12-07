import Proofs.Discv5ENRTextDecodeRISCV64ValidatePlatform

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView virtualMemory)

structure AtValidation (t : Machine) (base index length text : Address) : Prop where
  pc : t.regs.get? .PC = some (base+114#64)
  indexReg : GPR.x6.get t = some index
  lengthReg : GPR.x19.get t = some length
  textReg : GPR.x9.get t = some text

theorem validation_guard_frame {p : Placement} {s t : Machine} {base index length output : Address}
    (frame : RamFrame p s t output) : RamFrame p s (validationGuard t base index length) output :=
  frame.branch (base+118#64) (base+174#64) (length.toNat ≤ index.toNat)

theorem validation_guard_from_platform {p : Placement} {s t : Machine}
    {base index length text input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (state : AtValidation t base index length text) :
    ValidationGuardGrant p t base index length := by
  exact ⟨⟨platform.execution frame,state.pc⟩,state.indexReg,state.lengthReg,
    even_code_target platform.entryAlignment 174 (by decide),
    (platform.profile _ (frame.writeRegister .nextPC (base+118#64) rfl)).1⟩

private theorem validation_front_frames {p : Placement} {s t : Machine}
    {base index length text output : Address} (frame : RamFrame p s t output) (byte : BitVec 8) :
    RamFrame p s (validationGuard t base index length) output ∧
    RamFrame p s (validationAddress t base index length text) output ∧
    RamFrame p s (validationLoad t base index length text byte) output ∧
    RamFrame p s (validationCounter t base index length text byte) output := by
  have a : RamFrame p s (validationGuard t base index length) output := validation_guard_frame frame
  have b : RamFrame p s (validationAddress t base index length text) output :=
    a.writeLinear .x7 (text + index) (base+122#64) rfl
  have c : RamFrame p s (validationLoad t base index length text byte) output :=
    b.writeLinear .x7 (byte.zeroExtend 64) (base+126#64) rfl
  exact ⟨a,b,c,c.writeLinear .x6 (index+1#64) (base+128#64) rfl⟩

theorem validation_iteration_frame {p : Placement} {s t : Machine}
    {base index length text output : Address} (frame : RamFrame p s t output) :
    RamFrame p s (afterValidationByte p t base index length text) output :=
  classifier_frame (validation_front_frames (base:=base) (index:=index) (length:=length)
    (text:=text) frame (validationByte p t text index)).2.2.2 _

theorem validation_body_from_platform {p : Placement} {s t : Machine}
    {base index length text input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (state : AtValidation t base index length text)
    (read : Span (inputRegion p s input) (text + index) 1) :
    ValidationBodyGrant p t base index length text ∧ ClassifierGrant p
      (validationCounter t base index length text (validationByte p t text index)) base
      (validationByte p t text index) := by
  let byte := validationByte p t text index
  obtain ⟨a,b,c,d⟩ := validation_front_frames (base:=base) (index:=index) (length:=length) (text:=text) frame byte
  have staged := b.writeRegister .nextPC (base+126#64) rfl
  have lease := platform.read _ staged (text + index) 1 (.inl rfl) (by omega) (.inl read)
  have ctrPC : (validationCounter t base index length text byte).regs.get? .PC = some (base+128#64) :=
    read_put _ _ _
  have extracted : GPR.x7.get (validationCounter t base index length text byte) =
      some (byte.zeroExtend 64) :=
    (linear_get_other (validationLoad t base index length text byte) .x6 .x7 (index+1#64) (base+128#64) (by decide)).trans
      (linear_get_same (validationAddress t base index length text) .x7 (byte.zeroExtend 64) (base+126#64) (by decide))
  exact ⟨⟨validation_guard_from_platform platform frame state,platform.execution a,state.textReg,
    platform.execution b,lease,platform.execution c⟩,classifier_from_platform platform d ctrPC extracted⟩

theorem validation_next {p : Placement} {s t : Machine} {base index length text input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (before : AtValidation t base index length text) (due : index.toNat < length.toNat)
    (read : Span (inputRegion p s input) (text + index) 1)
    (valid : (alphabet (validationByte p t text index)).isSome = true) :
    AtValidation (afterValidationByte p t base index length text) base (index+1#64) length text := by
  obtain ⟨grants,classifier⟩ := validation_body_from_platform platform frame before read
  obtain ⟨_,_,_,_,pc⟩ := validation_iteration grants due classifier
  rw [if_pos valid] at pc
  have count := validation_iteration_counter p t base index length text
  have body := validation_iteration_keeps p t base index length text .x19
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have ptr := validation_iteration_keeps p t base index length text .x9
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨pc,count,body.trans before.lengthReg,ptr.trans before.textReg⟩

def SliceBytes (p : Placement) (s : Machine) (text : Address) (start : Nat) (bytes : List (BitVec 8)) : Prop :=
  ∀ i (fit : i < bytes.length), virtualMemory p s (text + BitVec.ofNat 64 (start + i)) = bytes[i]

theorem validation_scan_from_platform {p : Placement} {s t : Machine}
    {base text input output : Address} {offset : Nat} {bytes : List (BitVec 8)}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (state : AtValidation t base (BitVec.ofNat 64 offset)
      (BitVec.ofNat 64 ((countWord p s input).toNat - 4)) text)
    (start : text = textOffset p s input + input + 4#64)
    (available : offset + bytes.length = (countWord p s input).toNat - 4)
    (snapshot : SliceBytes p s text offset bytes) :
    ValidationScanGrant p base (BitVec.ofNat 64 ((countWord p s input).toNat - 4)) text t
      (BitVec.ofNat 64 offset) bytes := by
  have limit := input_count_bound platform.extents
  let total := (countWord p s input).toNat - 4
  let count := BitVec.ofNat 64 total
  have exactCount : count.toNat = total := by
    unfold count
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold total; omega)]
  induction bytes generalizing t offset with
  | nil =>
    have indexEq : BitVec.ofNat 64 offset = count := by
      unfold count total
      congr 1
    have done : count.toNat ≤ (BitVec.ofNat 64 offset).toNat := by rw [indexEq]; exact Nat.le_refl _
    exact .done (validation_guard_from_platform platform frame state) done
  | cons byte rest ih =>
    let index := BitVec.ofNat 64 offset
    have fits : offset < total := by simp only [List.length_cons] at available; unfold total; omega
    have due : index.toNat < count.toNat := by
      unfold index
      rw [exactCount,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold total at fits; omega)]
      exact fits
    have readable : Span (inputRegion p s input) (text + index) 1 := by
      have address : text + index = textOffset p s input + input + BitVec.ofNat 64 (4 + offset) := by
        unfold index
        rw [start,BitVec.add_assoc,show (4#64) = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
      rw [address]
      apply input_byte_span platform.extents
      unfold total at fits
      omega
    have initial : virtualMemory p s (text + index) = byte := by
      have found := snapshot 0 (by simp)
      simpa only [index,Nat.add_zero,List.getElem_cons_zero] using found
    have bytesAt : validationByte p t text index = byte := by
      have first := readable 0 (by decide)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at first
      exact (platform.virtualInput frame first).trans initial
    obtain ⟨body,classifier⟩ := validation_body_from_platform platform frame state readable
    refine .next due body bytesAt (by rwa [bytesAt] at classifier) ?_
    intro good
    have live : (alphabet (validationByte p t text index)).isSome = true := by rwa [bytesAt]
    have next := validation_next platform frame state due readable live
    have indexNext : index + 1#64 = BitVec.ofNat 64 (offset+1) := by
      unfold index
      rw [BitVec.ofNat_add]
    rw [indexNext]
    rw [indexNext] at next
    refine ih (validation_iteration_frame frame) next (by simp only [List.length_cons] at available; omega) ?_
    intro i bounded
    have old := snapshot (i+1) (by simp only [List.length_cons]; omega)
    have same : offset + 1 + i = offset + (i+1) := by omega
    rw [same]
    exact old

end Discv5.ENRTextDecode.RISCV64
