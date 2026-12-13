import ImportedProofs.Secp256k1PointMul.X86_64.ChildImage
import ImportedProofs.Secp256k1PointDouble.X86_64.Functional

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (Event)
open Secp256k1PointDouble (Valid)
open Secp256k1PointDouble.X86_64 (SerialEffect)

structure DoubleReady {base : Val} (inv : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = doubleBase base
  live : s.ms = none
  stack : s.regs.get .rsp = (childLink inv.cpu).base
  first : s.regs.get .rsi = (localRegion inv.cpu .accumulator).base
  output : s.regs.get .rdi = (localRegion inv.cpu .accumulator).base
  continuation : s.mem.readSize .q (s.regs.get .rsp) = base + 0x129#64
  reduced : Reduced s.mem (localRegion inv.cpu .accumulator).base
  point : Valid (pointAt s.mem (localRegion inv.cpu .accumulator).base)
  shared : Shared inv s

theorem DoubleReady.child_stack {base : Val} {inv : Invocation base} {s : Cpu}
    (ready : DoubleReady inv s) :
    Secp256k1PointDouble.X86_64.stack s = nested inv.cpu 400 := by
  change Region.mk (s.regs.get .rsp - 400#64) 400 = nested inv.cpu 400
  rw [ready.stack, child_link_base]
  congr 1
  exact (nested_base inv.cpu (by decide : 400 ≤ 560)).symm

theorem DoubleReady.child_link {base : Val} {inv : Invocation base} {s : Cpu}
    (ready : DoubleReady inv s) :
    Secp256k1PointDouble.X86_64.link s = childLink inv.cpu := by
  change Region.mk (s.regs.get .rsp) 8 = childLink inv.cpu
  rw [ready.stack]
  rfl

theorem DoubleReady.child_input {base : Val} {inv : Invocation base} {s : Cpu}
    (ready : DoubleReady inv s) :
    Secp256k1PointDouble.X86_64.source s = localRegion inv.cpu .accumulator := by
  change Region.mk (s.regs.get .rsi) 96 = localRegion inv.cpu .accumulator
  rw [ready.first]
  rfl

theorem DoubleReady.child_output {base : Val} {inv : Invocation base} {s : Cpu}
    (ready : DoubleReady inv s) :
    Secp256k1PointDouble.X86_64.destination s = localRegion inv.cpu .accumulator := by
  change Region.mk (s.regs.get .rdi) 96 = localRegion inv.cpu .accumulator
  rw [ready.output]
  rfl

private theorem double_link_word {base : Val} {inv : Invocation base} {s : Cpu}
    (ready : DoubleReady inv s) :
    s.mem.readSize .q (Secp256k1PointDouble.X86_64.link s).base = base + 0x129#64 :=
  ready.continuation

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
def doubleInvocation {base : Val} {inv : Invocation base} {s : Cpu} (ready : DoubleReady inv s) :
    Secp256k1PointDouble.X86_64.Invocation (doubleBase base) := by
  let scope := Secp256k1PointDouble.X86_64.scopeAt (doubleBase base) s
  have linkRegion := ready.child_link
  have frameRegion := ready.child_stack
  have sourceRegion := ready.child_input
  have targetRegion := ready.child_output
  have modRegion := double_modulus base
  have coefficientRegion := double_b3 base
  have fit : 400 ≤ 560 := by decide
  have stackContains := nested_inside inv.stackValid fit
  have linkContains := childLink_inside inv.stackValid
  have dataContains := local_inside inv.stackValid .accumulator
  have constContains := childModulus_inside inv.modulusValid
  refine {
    cpu := s
    authority := restrict scope inv.authority
    pc := ready.pc
    live := ready.live
    image := fun i => ready.shared.image (.double i)
    codeValid := fun i => inv.codeValid (.double i)
    code := ?_
    continuationCanonical := ?_
    continuationOutside := ?_
    stackValid := frameRegion ▸ nested_valid inv.stackValid fit
    linkValid := linkRegion ▸ childLink_valid inv.stackValid
    sourceValid := sourceRegion ▸ local_valid inv.stackValid .accumulator
    destinationValid := targetRegion ▸ local_valid inv.stackValid .accumulator
    modulusValid := modRegion ▸ childModulus_valid inv.modulusValid
    b3Valid := coefficientRegion ▸ inv.b3Valid
    aligned := by rw [ready.stack]; exact child_stack_aligned inv.aligned
    sourceAligned := by rw [sourceRegion]; exact local_aligned inv.aligned .accumulator
    destinationAligned := by rw [targetRegion]; exact local_aligned inv.aligned .accumulator
    modulusAligned := by rw [modRegion, childModulus_base]; exact inv.modulusAligned
    b3Aligned := by rw [coefficientRegion]; exact inv.b3Aligned
    compatible := Or.inl (ready.first.trans ready.output.symm)
    stackInput := by rw [frameRegion, sourceRegion]; exact nested_disjoint_local inv.stackValid fit _
    stackOutput := by rw [frameRegion, targetRegion]; exact nested_disjoint_local inv.stackValid fit _
    stackLink := by rw [frameRegion, linkRegion]; exact nested_disjoint_link inv.stackValid fit
    stackCode := ?_
    stackModulus := ?_
    stackB3 := ?_
    outputLink := by rw [targetRegion, linkRegion]; exact local_disjoint_link inv.stackValid _
    outputCode := ?_
    outputModulus := ?_
    outputB3 := ?_
    inputRead := ?_
    stackRead := ?_
    stackWrite := ?_
    linkRead := ?_
    outputWrite := ?_
    modulusRead := ?_
    b3Read := ?_
    modulusValue := by rw [modRegion, childModulus_base]; exact ready.shared.modulusValue
    inverseValue := by rw [modRegion, childModulus_base]; exact ready.shared.inverse
    b3Value := by rw [coefficientRegion]; exact ready.shared.coefficient
    xReduced := by rw [sourceRegion]; exact ready.reduced.x
    yReduced := by rw [sourceRegion]; exact ready.reduced.y
    zReduced := by rw [sourceRegion]; exact ready.reduced.z
    point := by rw [sourceRegion]; exact ready.point
    permissions := restrict_scoped scope inv.authority }
  · intro i
    apply restrict_code (inv.code (.double i))
    intro j bound
    exact Or.inl (Or.inl ⟨i, caller_region_contains_offset _ (inv.codeValid (.double i)) j bound⟩)
  · rw [double_link_word ready]
    exact wrapper_canonical inv (by decide : 0x129 < 502)
  · intro i
    rw [double_link_word ready]
    exact double_return_outside _ i
  · intro i p h
    exact inv.stackCode (.double i) p ⟨stackContains p (frameRegion ▸ h.1), h.2⟩
  · intro p h
    exact inv.stackModulus p ⟨stackContains p (frameRegion ▸ h.1), constContains p (modRegion ▸ h.2)⟩
  · intro p h
    exact inv.stackB3 p ⟨stackContains p (frameRegion ▸ h.1), coefficientRegion ▸ h.2⟩
  · intro i p h
    exact inv.stackCode (.double i) p ⟨dataContains p (targetRegion ▸ h.1), h.2⟩
  · intro p h
    exact inv.stackModulus p ⟨dataContains p (targetRegion ▸ h.1), constContains p (modRegion ▸ h.2)⟩
  · intro p h
    exact inv.stackB3 p ⟨dataContains p (targetRegion ▸ h.1), coefficientRegion ▸ h.2⟩
  · apply restrict_read
    · rw [sourceRegion]; exact fun p h => inv.stackRead p (dataContains p h)
    · intro p h
      exact Or.inr (Or.inr (targetRegion ▸ sourceRegion ▸ h))
  · apply restrict_read
    · rw [frameRegion]; exact fun p h => inv.stackRead p (stackContains p h)
    · exact fun p h => Or.inr (Or.inl h)
  · apply restrict_write
    · rw [frameRegion]; exact fun p h => inv.stackWrite p (stackContains p h)
    · exact fun p h => Or.inl h
  · apply restrict_read
    · rw [linkRegion]; exact fun p h => inv.stackRead p (linkContains p h)
    · exact fun p h => Or.inl (Or.inr (Or.inl h))
  · apply restrict_write
    · rw [targetRegion]; exact fun p h => inv.stackWrite p (dataContains p h)
    · exact fun p h => Or.inr h
  · apply restrict_read
    · rw [modRegion]; exact fun p h => inv.modulusRead p (constContains p h)
    · exact fun p h => Or.inl (Or.inr (Or.inr (Or.inl h)))
  · apply restrict_read
    · rw [coefficientRegion]; exact inv.b3Read
    · exact fun p h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem run_double {base : Val} {inv : Invocation base} {s : Cpu} (ready : DoubleReady inv s) :
    ∃ (events : List Event) (t : Cpu), LinkedReplay (familyAt base) inv.authority s events t ∧
      SerialEffect (doubleInvocation ready) events t := by
  obtain ⟨events, out, checked⟩ :=
    Secp256k1PointDouble.X86_64.execute_serial (doubleInvocation ready)
  exact ⟨events, out, embed_double (widen checked.run), checked⟩

end Discv5.Imported.Secp256k1PointMul.X86_64
