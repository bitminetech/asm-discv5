import Proofs.Discv5ENRTextDecodeRISCV64Platform

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stackPointer slotPC)

private theorem aligned_offset {a : Address} (aligned : a.toNat % 8 = 0) (n : Nat)
    (byEight : n % 8 = 0) : (a + BitVec.ofNat 64 n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),aligned,byEight]

theorem even_code_target {base : Address} (aligned : base.toNat % 4 = 0) (off : Nat)
    (even : off % 2 = 0) : Sail.BitVec.access (base + BitVec.ofNat 64 off) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),
    Nat.add_mod,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),even]
  omega

private theorem spill_keeps (p : Placement) (s : Machine) (base : Address)
    (r : Register) (n : Nat) (pc : r ≠ .PC) (npc : r ≠ .nextPC) (sp : r ≠ .x2) :
    (spilled p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    unfold spilled Discv5.Bucket.RISCV64.pushState Discv5.Bucket.RISCV64.allocation
    rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ sp,read_put_other _ _ _ _ npc]
  | succ n ih =>
    unfold spilled Discv5.Bucket.RISCV64.pushState
    rw [read_put_other _ _ _ _ pc,Discv5.Bucket.RISCV64.word_regs,read_put_other _ _ _ _ npc]
    exact ih

private theorem ingress_frames {p : Placement} {s t : Machine} {base input output : Address}
    (f : RamFrame p s t output) :
    RamFrame p s (afterOutputPtr t base output) output ∧
    RamFrame p s (afterInputPtr t base input output) output ∧
    RamFrame p s (afterInvalid t base input output) output ∧
    RamFrame p s (afterTextCount p t base input output) output ∧
    RamFrame p s (afterMinimum p t base input output) output ∧
    RamFrame p s (ingressState p t base input output) output := by
  have a : RamFrame p s (afterOutputPtr t base output) output := f.writeLinear .x18 output (base+30#64) rfl
  have b : RamFrame p s (afterInputPtr t base input output) output := a.writeLinear .x5 input (base+32#64) rfl
  have c : RamFrame p s (afterInvalid t base input output) output := b.writeLinear .x10 5 (base+34#64) rfl
  have d : RamFrame p s (afterTextCount p t base input output) output :=
    c.writeLinear .x19 (countWord p t input) (base+38#64) rfl
  have e : RamFrame p s (afterMinimum p t base input output) output := d.writeLinear .x17 4 (base+40#64) rfl
  exact ⟨a,b,c,d,e,e.branch (base+44#64) (base+326#64) ((countWord p t input).toNat < 4)⟩

theorem ingress_from_platform {p : Placement} {s t : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (atPC : t.regs.get? .PC = some (base+28#64))
    (inputReg : GPR.x10.get t = some input) (outputReg : GPR.x11.get t = some output) :
    IngressGrant p t base input output := by
  obtain ⟨a,b,c,d,e,_⟩ := ingress_frames (base:=base) (input:=input) frame
  have fit := platform.extents.textFits
  have min := platform.extents.offsetLower
  have read : Span (inputRegion p s input) (input+16#64) 8 :=
    slice_span platform.extents.inputExtent 16 8 (by omega)
  have aligned : (input+16#64).toNat % 8 = 0 := aligned_offset platform.extents.inputAligned 16 (by decide)
  refine ⟨platform.execution frame,atPC,inputReg,outputReg,platform.execution a,
    platform.execution b,platform.execution c,platform.execution d,platform.execution e,?_,aligned,?_⟩
  · exact platform.read _ (c.writeRegister .nextPC (base+38#64) rfl) _ 8 (.inr rfl) aligned (.inl read)
  · exact (platform.profile _ (e.writeRegister .nextPC (base+44#64) rfl)).1

private theorem descriptor_reg (p : Placement) (s : Machine) (base input output : Address) :
    GPR.x5.get (ingressState p s base input output) = some input := by
  have a : GPR.x5.get (afterInputPtr s base input output) = some input :=
    linear_get_same (afterOutputPtr s base output) .x5 input (base+32#64) (by decide)
  have b : GPR.x5.get (afterInvalid s base input output) = some input :=
    (linear_get_other (afterInputPtr s base input output) .x10 .x5 5 (base+34#64) (by decide)).trans a
  have c : GPR.x5.get (afterTextCount p s base input output) = some input :=
    (linear_get_other (afterInvalid s base input output) .x19 .x5 (countWord p s input) (base+38#64) (by decide)).trans b
  have d : GPR.x5.get (afterMinimum p s base input output) = some input :=
    (linear_get_other (afterTextCount p s base input output) .x17 .x5 4 (base+40#64) (by decide)).trans c
  unfold ingressState afterCountBranch
  split <;> simp only [GPR.get_pc,GPR.get_next] <;> exact d

private theorem descriptor_frames {p : Placement} {s t : Machine} {base input output : Address}
    (frame : RamFrame p s t output) :
    let q := ingressState p t base input output
    let off := textOffset p q input
    RamFrame p s (afterOffset q base off) output ∧ RamFrame p s (prefixStart p t base input output) output := by
  intro q off
  have f := (ingress_frames (base:=base) (input:=input) frame).2.2.2.2.2
  have a := f.writeLinear .x9 off (base+48#64) rfl
  exact ⟨a,a.writeLinear .x9 (off + input) (base+50#64) rfl⟩

theorem offset_from_platform {p : Placement} {s t : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (enough : 4 ≤ (countWord p t input).toNat) :
    OffsetGrant p (ingressState p t base input output) base input := by
  let q := ingressState p t base input output
  have f := (ingress_frames (base:=base) (input:=input) frame).2.2.2.2.2
  have a := (descriptor_frames (base:=base) (input:=input) frame).1
  have pc := ingress_pc p t base input output
  rw [if_neg (show ¬ (countWord p t input).toNat < 4 by omega)] at pc
  have aligned : (input+8#64).toNat % 8 = 0 := aligned_offset platform.extents.inputAligned 8 (by decide)
  have fit := platform.extents.textFits
  have lower := platform.extents.offsetLower
  have read : Span (inputRegion p s input) (input+8#64) 8 :=
    slice_span platform.extents.inputExtent 8 8 (by omega)
  exact ⟨platform.execution f,pc,descriptor_reg p t base input output,
    platform.read _ (f.writeRegister .nextPC (base+48#64) rfl) _ 8 (.inr rfl) aligned (.inl read),
    aligned,platform.execution a⟩

private theorem prefix_step_frames {p : Placement} {s t : Machine} {base output : Address}
    (frame : RamFrame p s t output) (i : Nat) (byte : BitVec 8) :
    RamFrame p s (afterPrefixLoad t base i byte) output ∧
    RamFrame p s (afterPrefixConstant t base i byte) output ∧
    RamFrame p s (afterPrefixBranch t base i byte) output := by
  have a : RamFrame p s (afterPrefixLoad t base i byte) output :=
    frame.writeLinear .x6 (byte.zeroExtend 64) (prefixPC base i + 4#64) rfl
  have b : RamFrame p s (afterPrefixConstant t base i byte) output :=
    a.writeLinear .x17 ((expectedPrefix i).zeroExtend 64) (prefixPC base i + 8#64) rfl
  refine ⟨a,b,?_⟩
  unfold afterPrefixBranch
  split
  · exact (b.writeRegister .nextPC (prefixPC base (i+1)) rfl).writeRegister .PC _ rfl
  · exact ((b.writeRegister .nextPC (prefixPC base (i+1)) rfl).writeRegister .nextPC _ rfl).writeRegister .PC _ rfl

theorem prefix_frame {p : Placement} {s t : Machine} {base text output : Address}
    (frame : RamFrame p s t output) (n : Nat) :
    RamFrame p s (prefixChecked p t base text n) output := by
  induction n with
  | zero => exact frame
  | succ n ih => exact (prefix_step_frames (base:=base) ih n (octet p t text n)).2.2

theorem prefix_from_platform {p : Placement} {s t : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (enough : 4 ≤ (countWord p t input).toNat) (i : Fin 4)
    (earlier : ∀ j < i.val, octet p (prefixStart p t base input output)
      (inputAddress p t base input output) j = expectedPrefix j) :
    PrefixGrant p (checkedPrefix p t base input output i.val) base (inputAddress p t base input output) i := by
  let start := prefixStart p t base input output
  let text := inputAddress p t base input output
  let current := checkedPrefix p t base input output i.val
  have currentFrame := prefix_frame (base:=base) (text:=text)
    (descriptor_frames (base:=base) (input:=input) frame).2 i.val
  have pointer : GPR.x9.get start = some text :=
    linear_get_same _ .x9 _ _ (by decide)
  have startPC : start.regs.get? .PC = some (prefixPC base 0) := read_put _ _ _
  have pc := checked_pc p start base text i.val startPC earlier
  have ptr := (checked_text p start base text i.val).trans pointer
  obtain ⟨a,b,_⟩ := prefix_step_frames (base:=base) currentFrame i.val (octet p current text i.val)
  have size := (platform.inputWords frame).1
  have off := (entered_offset (p:=p) (s:=t) (base:=base) (input:=input) (output:=output)).trans
    (platform.inputWords frame).2
  have addr : inputAddress p t base input output = textOffset p s input + input := by
    unfold inputAddress
    rw [off]
  have fit : i.val < (countWord p s input).toNat := by rw [← size]; exact Nat.lt_of_lt_of_le i.isLt enough
  have readable := input_byte_span platform.extents i.val fit
  have grant : ReadBoundary p (put current .nextPC (prefixPC base i.val + 4#64))
      (text + BitVec.ofNat 64 i.val) 1 := by
    apply platform.read _ (currentFrame.writeRegister .nextPC (prefixPC base i.val + 4#64) rfl) _ 1 (.inl rfl) (by omega)
    apply Or.inl
    change Span (inputRegion p s input) (inputAddress p t base input output + BitVec.ofNat 64 i.val) 1
    rw [addr]
    exact readable
  exact ⟨platform.execution currentFrame,pc,ptr,grant,platform.execution a,platform.execution b,
    (platform.profile _ (b.writeRegister .nextPC (prefixPC base (i.val+1)) rfl)).1⟩

private theorem count_reg (p : Placement) (t : Machine) (base input output : Address) :
    GPR.x19.get (ingressState p t base input output) = some (countWord p t input) := by
  have a : GPR.x19.get (afterTextCount p t base input output) = some (countWord p t input) :=
    linear_get_same (afterInvalid t base input output) .x19 (countWord p t input) (base+38#64) (by decide)
  have b : GPR.x19.get (afterMinimum p t base input output) = some (countWord p t input) :=
    (linear_get_other (afterTextCount p t base input output) .x17 .x19 4 (base+40#64) (by decide)).trans a
  unfold ingressState afterCountBranch
  split <;> simp only [GPR.get_pc,GPR.get_next] <;> exact b

private theorem prefix_keeps_length (p : Placement) (t : Machine) (base text : Address) (n : Nat) :
    GPR.x19.get (prefixChecked p t base text n) = GPR.x19.get t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold prefixChecked afterPrefixBranch
    split <;>
      simp only [GPR.get_pc,GPR.get_next,afterPrefixConstant,afterPrefixLoad,
        linear_get_other _ _ _ _ _ (by decide : GPR.x19 ≠ .x17),
        linear_get_other _ _ _ _ _ (by decide : GPR.x19 ≠ .x6),ih]

private theorem body_frames {p : Placement} {s t : Machine} {base input output : Address}
    (f : RamFrame p s t output) :
    let text := inputAddress p t base input output
    let length := countWord p t input
    let prepared := checkedPrefix p t base input output 4
    RamFrame p s (bodyPointer prepared base text) output ∧
    RamFrame p s (bodyCount prepared base text length) output ∧
    RamFrame p s (bodyResidue prepared base text length) output ∧
    RamFrame p s (bodyLiteral prepared base text length) output ∧
    RamFrame p s (checkedBody p t base input output) output := by
  intro text length prepared
  have before : RamFrame p s prepared output :=
    prefix_frame (base:=base) (text:=text) (descriptor_frames (base:=base) (input:=input) f).2 4
  have a : RamFrame p s (bodyPointer prepared base text) output :=
    before.writeLinear .x9 (text+4#64) (base+100#64) rfl
  have b : RamFrame p s (bodyCount prepared base text length) output :=
    a.writeLinear .x19 (length-4#64) (base+102#64) rfl
  have c : RamFrame p s (bodyResidue prepared base text length) output :=
    b.writeLinear .x5 ((length-4#64) &&& 3#64) (base+106#64) rfl
  have d : RamFrame p s (bodyLiteral prepared base text length) output :=
    c.writeLinear .x17 1 (base+108#64) rfl
  exact ⟨a,b,c,d,d.branch (base+112#64) (base+326#64) (((length-4#64) &&& 3#64) = 1#64)⟩

theorem body_from_platform {p : Placement} {s t : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output) (frame : RamFrame p s t output)
    (valid : prefixValid p t base input output) :
    BodyGrant p (checkedPrefix p t base input output 4) base
      (inputAddress p t base input output) (countWord p t input) := by
  let text := inputAddress p t base input output
  let stage := prefixStart p t base input output
  let length := countWord p t input
  have stagePC : stage.regs.get? .PC = some (prefixPC base 0) := read_put _ _ _
  have pc := checked_pc p stage base text 4 stagePC valid
  have startFrame := prefix_frame (base:=base) (text:=text)
    (descriptor_frames (base:=base) (input:=input) frame).2 4
  obtain ⟨a,b,c,d,_⟩ := body_frames (base:=base) (input:=input) frame
  have ptr : GPR.x9.get stage = some text := linear_get_same _ .x9 _ _ (by decide)
  have count : GPR.x19.get stage = some length :=
    (linear_get_other _ _ _ _ _ (by decide)).trans
      ((linear_get_other _ _ _ _ _ (by decide)).trans (count_reg p t base input output))
  exact ⟨⟨platform.execution startFrame,pc⟩,(checked_text p stage base text 4).trans ptr,
    (prefix_keeps_length p stage base text 4).trans count,platform.execution a,platform.execution b,
    platform.execution c,platform.execution d,even_code_target platform.entryAlignment 326 (by decide),
    (platform.profile _ (d.writeRegister .nextPC (base+112#64) rfl)).1⟩

theorem front_from_platform {p : Placement} {s : Machine} {base input output : Address}
    (platform : LinuxPlatform p s base input output) (inputReg : s.regs.get? .x10 = some input)
    (outputReg : s.regs.get? .x11 = some output) :
    FrontGrant p (spilled p s base 13) base input output := by
  let t := spilled p s base 13
  have frame : RamFrame p s t output := spill_frame p s base output 13 (by decide)
  have ireg : GPR.x10.get t = some input := (spill_keeps p s base .x10 13 (by decide) (by decide) (by decide)).trans inputReg
  have oreg : GPR.x11.get t = some output := (spill_keeps p s base .x11 13 (by decide) (by decide) (by decide)).trans outputReg
  have pc : t.regs.get? .PC = some (base+28#64) := read_put _ _ _
  exact ⟨ingress_from_platform platform frame pc ireg oreg,offset_from_platform platform frame,
    prefix_from_platform platform frame,fun _ => body_from_platform platform frame,
    fun _ => platform.execution (body_frames (base:=base) (input:=input) frame).2.2.2.2⟩

theorem front_candidate_frame {p : Placement} {s t u : Machine} {base input output : Address}
    (frame : RamFrame p s t output) (candidate : FrontCandidate p t base input output u) :
    RamFrame p s u output := by
  cases candidate with
  | count => exact (ingress_frames (base:=base) (input:=input) frame).2.2.2.2.2
  | prefixRejected i =>
    exact prefix_frame (base:=base) (text:=inputAddress p t base input output)
      (descriptor_frames (base:=base) (input:=input) frame).2 (i.val+1)
  | body => exact (body_frames (base:=base) (input:=input) frame).2.2.2.2
  | scan => exact ((body_frames (base:=base) (input:=input) frame).2.2.2.2).writeLinear .x6 0 (base+114#64) rfl

private theorem ingress_rest (p : Placement) (t : Machine) (base input output : Address) (r : GPR)
    (r18 : r ≠ .x18) (r5 : r ≠ .x5) (r10 : r ≠ .x10) (r19 : r ≠ .x19) (r17 : r ≠ .x17) :
    r.get (ingressState p t base input output) = r.get t := by
  have a : r.get (afterOutputPtr t base output) = r.get t :=
    linear_get_other t .x18 r output _ r18
  have b : r.get (afterInputPtr t base input output) = r.get t :=
    (linear_get_other (afterOutputPtr t base output) .x5 r input _ r5).trans a
  have c : r.get (afterInvalid t base input output) = r.get t :=
    (linear_get_other (afterInputPtr t base input output) .x10 r 5 _ r10).trans b
  have d : r.get (afterTextCount p t base input output) = r.get t :=
    (linear_get_other (afterInvalid t base input output) .x19 r (countWord p t input) _ r19).trans c
  have e : r.get (afterMinimum p t base input output) = r.get t :=
    (linear_get_other (afterTextCount p t base input output) .x17 r 4 _ r17).trans d
  unfold ingressState afterCountBranch
  split <;> simp only [GPR.get_pc,GPR.get_next] <;> exact e

private theorem ingress_output (p : Placement) (t : Machine) (base input output : Address) :
    GPR.x18.get (ingressState p t base input output) = some output := by
  have a : GPR.x18.get (afterOutputPtr t base output) = some output :=
    linear_get_same t .x18 output _ (by decide)
  have b : GPR.x18.get (afterInputPtr t base input output) = some output :=
    (linear_get_other (afterOutputPtr t base output) .x5 .x18 input _ (by decide)).trans a
  have c : GPR.x18.get (afterInvalid t base input output) = some output :=
    (linear_get_other (afterInputPtr t base input output) .x10 .x18 5 _ (by decide)).trans b
  have d : GPR.x18.get (afterTextCount p t base input output) = some output :=
    (linear_get_other (afterInvalid t base input output) .x19 .x18 (countWord p t input) _ (by decide)).trans c
  have e : GPR.x18.get (afterMinimum p t base input output) = some output :=
    (linear_get_other (afterTextCount p t base input output) .x17 .x18 4 _ (by decide)).trans d
  unfold ingressState afterCountBranch
  split <;> simp only [GPR.get_pc,GPR.get_next] <;> exact e

private theorem checked_prefix_keeps (p : Placement) (t : Machine) (base text : Address) (n : Nat) (r : GPR)
    (r6 : r ≠ .x6) (r17 : r ≠ .x17) :
    r.get (prefixChecked p t base text n) = r.get t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold prefixChecked afterPrefixBranch
    split <;>
      simp only [GPR.get_pc,GPR.get_next,afterPrefixConstant,afterPrefixLoad,
        linear_get_other _ _ _ _ _ r6,linear_get_other _ _ _ _ _ r17,ih]

private theorem checked_body_keeps (t : Machine) (base text length : Address) (r : GPR)
    (r9 : r ≠ .x9) (r19 : r ≠ .x19) (r5 : r ≠ .x5) (r17 : r ≠ .x17) :
    r.get (afterBodyCheck t base text length) = r.get t := by
  have a : r.get (bodyPointer t base text) = r.get t :=
    linear_get_other t .x9 r (text+4#64) _ r9
  have b : r.get (bodyCount t base text length) = r.get t :=
    (linear_get_other (bodyPointer t base text) .x19 r (length-4#64) _ r19).trans a
  have c : r.get (bodyResidue t base text length) = r.get t :=
    (linear_get_other (bodyCount t base text length) .x5 r ((length-4#64) &&& 3#64) _ r5).trans b
  have d : r.get (bodyLiteral t base text length) = r.get t :=
    (linear_get_other (bodyResidue t base text length) .x17 r 1 _ r17).trans c
  unfold afterBodyCheck
  split <;> simp only [GPR.get_pc,GPR.get_next] <;> exact d

private theorem front_after_ingress_keeps {p : Placement} {t u : Machine} {base input output : Address}
    (candidate : FrontCandidate p t base input output u) (r : GPR)
    (r5 : r ≠ .x5) (r6 : r ≠ .x6) (r9 : r ≠ .x9) (r17 : r ≠ .x17) (r19 : r ≠ .x19) :
    r.get u = r.get (ingressState p t base input output) := by
  let q := ingressState p t base input output
  let a := prefixStart p t base input output
  let text := inputAddress p t base input output
  let off := textOffset p q input
  have first : r.get (afterOffset q base off) = r.get q :=
    linear_get_other q .x9 r off _ r9
  have current : r.get a = r.get q :=
    (linear_get_other (afterOffset q base off) .x9 r (off + input) (base+50#64) r9).trans first
  have pre (n : Nat) : r.get (checkedPrefix p t base input output n) = r.get q :=
    (checked_prefix_keeps p a base text n r r6 r17).trans current
  have body : r.get (checkedBody p t base input output) = r.get q :=
    (checked_body_keeps (checkedPrefix p t base input output 4) base text (countWord p t input)
      r r9 r19 r5 r17).trans (pre 4)
  cases candidate with
  | count => rfl
  | prefixRejected i => exact pre (i.val+1)
  | body => exact body
  | scan => exact (linear_get_other (checkedBody p t base input output) .x6 r 0 _ r6).trans body

theorem front_candidate_abi {p : Placement} {t u : Machine} {base input output : Address}
    (candidate : FrontCandidate p t base input output u) :
    GPR.x2.get u = GPR.x2.get t ∧ GPR.x18.get u = some output := by
  have sp := front_after_ingress_keeps candidate .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have dst := front_after_ingress_keeps candidate .x18 (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨sp.trans (ingress_rest p t base input output .x2
    (by decide) (by decide) (by decide) (by decide) (by decide)),dst.trans (ingress_output p t base input output)⟩

end Discv5.ENRTextDecode.RISCV64
