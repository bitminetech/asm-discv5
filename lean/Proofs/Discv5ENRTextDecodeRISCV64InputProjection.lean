import Proofs.Discv5ENRTextDecodeRISCV64Call

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView virtualMemory)

def textBytes (p : Placement) (s : Machine) (descriptor : Address) : List (BitVec 8) :=
  List.ofFn fun i : Fin (countWord p s descriptor).toNat =>
    octet p s (textOffset p s descriptor + descriptor) i.val

theorem entered_offset {p : Placement} {s : Machine} {base input output : Address} :
    textOffset p (ingressState p s base input output) input = textOffset p s input := by
  unfold textOffset codeView virtualMemory
  rw [show (ingressState p s base input output).mem = s.mem from ingress_mem p s base input output]

theorem input_snapshot (p : Placement) (s : Machine) (base input output : Address) :
    TextSnapshot p s base input output (textBytes p s input) := by
  have size : (textBytes p s input).length = (countWord p s input).toNat := by
    simp only [textBytes,List.length_ofFn]
  refine ⟨size,?_⟩
  intro fit i prefixBound
  have within : i < (countWord p s input).toNat := by omega
  have offset := entered_offset (p:=p) (s:=s) (base:=base) (input:=input) (output:=output)
  have m0 := ingress_mem p s base input output
  have m1 := (offset_frame (ingressState p s base input output) base input
    (textOffset p (ingressState p s base input output) input)).1
  have same : (prefixStart p s base input output).mem = s.mem := m1.trans m0
  have address : inputAddress p s base input output = textOffset p s input + input := by
    unfold inputAddress
    rw [offset]
  rw [address]
  have read : octet p (prefixStart p s base input output) (textOffset p s input + input) i =
      octet p s (textOffset p s input + input) i := by
    unfold octet codeView virtualMemory
    rw [same]
  rw [read]
  simp only [textBytes,List.getElem?_ofFn,within,dif_pos]

theorem mapped_bytes_equal {p : Placement} {s t : Machine} {a : Address}
    (n : Nat) (agree : ∀ i < n, virtualMemory p s (a + BitVec.ofNat 64 i) =
      virtualMemory p t (a + BitVec.ofNat 64 i)) :
    mappedBytes (codeView p s) a n = mappedBytes (codeView p t) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have first : (codeView p s).byteAt a = (codeView p t).byteAt a := by
      have observed := agree 0 (by omega)
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at observed
      exact observed
    cases n with
    | zero => exact first
    | succ n =>
      have tail : ∀ i < n+1, virtualMemory p s (a + 1#64 + BitVec.ofNat 64 i) =
          virtualMemory p t (a + 1#64 + BitVec.ofNat 64 i) := by
        intro i fit
        rw [BitVec.add_assoc,show 1#64 = BitVec.ofNat 64 1 from rfl,← BitVec.ofNat_add]
        exact agree (1 + i) (by omega)
      have rest := ih (a:=a+1#64) tail
      change mappedBytes (codeView p s) (a+1#64) (n+1) ++ (codeView p s).byteAt a =
        mappedBytes (codeView p t) (a+1#64) (n+1) ++ (codeView p t).byteAt a
      rw [first,rest]

set_option maxRecDepth 3000 in
theorem original_text_after_spill (p : Placement) (s : Machine) (base descriptor : Address)
    (countOutside : ∀ i < 8, ¬ StackByte p s (p.physical (descriptor+16#64 + BitVec.ofNat 64 i)))
    (offsetOutside : ∀ i < 8, ¬ StackByte p s (p.physical (descriptor+8#64 + BitVec.ofNat 64 i)))
    (textOutside : ∀ i < (countWord p s descriptor).toNat,
      ¬ StackByte p s (p.physical (textOffset p s descriptor + descriptor + BitVec.ofNat 64 i))) :
    textBytes p (spilled p s base 13) descriptor = textBytes p s descriptor := by
  let t := spilled p s base 13
  have stable (a : Address) (outside : ¬ StackByte p s (p.physical a)) :
      virtualMemory p t a = virtualMemory p s a := by
    change (t.mem[(p.physical a).toNat]?).getD 0 = (s.mem[(p.physical a).toNat]?).getD 0
    exact congrArg (fun value => value.getD 0) (spilled_memory_outside p s base (p.physical a) outside)
  have count : countWord p t descriptor = countWord p s descriptor :=
    mapped_bytes_equal 8 (fun i fit => stable _ (countOutside i fit))
  have off : textOffset p t descriptor = textOffset p s descriptor :=
    mapped_bytes_equal 8 (fun i fit => stable _ (offsetOutside i fit))
  unfold textBytes
  rw [count,off]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_ofFn]
  by_cases fit : i < (countWord p s descriptor).toNat
  · rw [dif_pos fit,dif_pos fit]
    have same := stable (textOffset p s descriptor + descriptor + BitVec.ofNat 64 i) (textOutside i fit)
    change some (virtualMemory p t _) = some (virtualMemory p s _)
    exact congrArg some same
  · rw [dif_neg fit,dif_neg fit]

end Discv5.ENRTextDecode.RISCV64
