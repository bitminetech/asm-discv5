import ImportedProofs.Secp256k1PointMul.X86_64.ChildImage
import ImportedProofs.Secp256k1PointAdd.X86_64.Functional

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (Event)
open Secp256k1PointDouble (Valid)
open Secp256k1PointAdd.X86_64 (Input SerialEffect)

set_option maxRecDepth 16000

def inputSlot : Input → Local
  | .first => .accumulator
  | .second => .base

structure AddReady {base : Val} (inv : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = addBase base
  live : s.ms = none
  stack : s.regs.get .rsp = (childLink inv.cpu).base
  argument : ∀ i : Input, s.regs.get i.register = (localRegion inv.cpu (inputSlot i)).base
  output : s.regs.get .rdi = (localRegion inv.cpu .candidate).base
  continuation : s.mem.readSize .q (s.regs.get .rsp) = base + 0x13e#64
  reduced : ∀ i, Reduced s.mem (localRegion inv.cpu (inputSlot i)).base
  point : ∀ i, Valid (pointAt s.mem (localRegion inv.cpu (inputSlot i)).base)
  shared : Shared inv s

theorem AddReady.child_stack {base : Val} {inv : Invocation base} {s : Cpu}
    (ready : AddReady inv s) :
    Secp256k1PointAdd.X86_64.stack s = nested inv.cpu 560 := by
  change Region.mk (s.regs.get .rsp - 560#64) 560 = nested inv.cpu 560
  rw [ready.stack, child_link_base]
  congr 1
  exact (nested_base inv.cpu (by decide : 560 ≤ 560)).symm

theorem AddReady.child_link {base : Val} {inv : Invocation base} {s : Cpu}
    (ready : AddReady inv s) :
    Secp256k1PointAdd.X86_64.link s = childLink inv.cpu := by
  change Region.mk (s.regs.get .rsp) 8 = childLink inv.cpu
  rw [ready.stack]
  rfl

theorem AddReady.child_input {base : Val} {inv : Invocation base} {s : Cpu}
    (ready : AddReady inv s) (i : Input) :
    Secp256k1PointAdd.X86_64.source s i = localRegion inv.cpu (inputSlot i) := by
  change Region.mk (s.regs.get i.register) 96 = localRegion inv.cpu (inputSlot i)
  rw [ready.argument i]
  rfl

theorem AddReady.child_output {base : Val} {inv : Invocation base} {s : Cpu}
    (ready : AddReady inv s) :
    Secp256k1PointAdd.X86_64.destination s = localRegion inv.cpu .candidate := by
  change Region.mk (s.regs.get .rdi) 96 = localRegion inv.cpu .candidate
  rw [ready.output]
  rfl

private theorem add_link_word {base : Val} {inv : Invocation base} {s : Cpu}
    (ready : AddReady inv s) :
    s.mem.readSize .q (Secp256k1PointAdd.X86_64.link s).base = base + 0x13e#64 :=
  ready.continuation

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
def addInvocation {base : Val} {inv : Invocation base} {s : Cpu} (ready : AddReady inv s) :
    Secp256k1PointAdd.X86_64.Invocation (addBase base) := by
  let scope := Secp256k1PointAdd.X86_64.scopeAt (addBase base) s
  have linkRegion := ready.child_link
  have frameRegion := ready.child_stack
  have sourceRegion := ready.child_input
  have targetRegion := ready.child_output
  have modRegion := add_modulus base
  have coefficientRegion : Secp256k1PointAdd.X86_64.b3 (addBase base) = b3 base := rfl
  have fit : 560 ≤ 560 := by decide
  have stackContains := nested_inside inv.stackValid fit
  have linkContains := childLink_inside inv.stackValid
  have dataContains := local_inside inv.stackValid .candidate
  have constContains := childModulus_inside inv.modulusValid
  refine {
    cpu := s
    authority := restrict scope inv.authority
    pc := ready.pc
    live := ready.live
    image := fun i => ready.shared.image (.add i)
    codeValid := fun i => inv.codeValid (.add i)
    code := ?_
    continuationCanonical := ?_
    continuationOutside := ?_
    stackValid := frameRegion ▸ nested_valid inv.stackValid fit
    linkValid := linkRegion ▸ childLink_valid inv.stackValid
    sourceValid := fun i => sourceRegion i ▸ local_valid inv.stackValid (inputSlot i)
    destinationValid := targetRegion ▸ local_valid inv.stackValid .candidate
    modulusValid := modRegion ▸ childModulus_valid inv.modulusValid
    b3Valid := coefficientRegion ▸ inv.b3Valid
    aligned := by rw [ready.stack]; exact child_stack_aligned inv.aligned
    sourceAligned := by intro i; rw [sourceRegion i]; exact local_aligned inv.aligned (inputSlot i)
    destinationAligned := by rw [targetRegion]; exact local_aligned inv.aligned .candidate
    modulusAligned := by rw [modRegion, childModulus_base]; exact inv.modulusAligned
    b3Aligned := by rw [coefficientRegion]; exact inv.b3Aligned
    compatible := by
      intro i
      rw [sourceRegion i, targetRegion]
      exact Or.inr (local_disjoint inv.stackValid (by cases i <;> decide))
    stackInput := by intro i; rw [frameRegion, sourceRegion i]; exact nested_disjoint_local inv.stackValid fit _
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
    xReduced := by intro i; rw [sourceRegion i]; exact (ready.reduced i).x
    yReduced := by intro i; rw [sourceRegion i]; exact (ready.reduced i).y
    zReduced := by intro i; rw [sourceRegion i]; exact (ready.reduced i).z
    point := by intro i; rw [sourceRegion i]; exact ready.point i
    permissions := restrict_scoped scope inv.authority }
  · intro i
    apply restrict_code (inv.code (.add i))
    intro j bound
    exact Or.inl (Or.inl ⟨i, caller_region_contains_offset _ (inv.codeValid (.add i)) j bound⟩)
  · rw [add_link_word ready]
    exact wrapper_canonical inv (by decide : 0x13e < 502)
  · intro i
    rw [add_link_word ready]
    exact add_return_outside _ i
  · intro i p h
    exact inv.stackCode (.add i) p ⟨stackContains p (frameRegion ▸ h.1), h.2⟩
  · intro p h
    exact inv.stackModulus p ⟨stackContains p (frameRegion ▸ h.1), constContains p (modRegion ▸ h.2)⟩
  · intro p h
    exact inv.stackB3 p ⟨stackContains p (frameRegion ▸ h.1), coefficientRegion ▸ h.2⟩
  · intro i p h
    exact inv.stackCode (.add i) p ⟨dataContains p (targetRegion ▸ h.1), h.2⟩
  · intro p h
    exact inv.stackModulus p ⟨dataContains p (targetRegion ▸ h.1), constContains p (modRegion ▸ h.2)⟩
  · intro p h
    exact inv.stackB3 p ⟨dataContains p (targetRegion ▸ h.1), coefficientRegion ▸ h.2⟩
  · intro i
    apply restrict_read
    · rw [sourceRegion i]
      exact fun p h => inv.stackRead p (local_inside inv.stackValid (inputSlot i) p h)
    · intro p hit
      exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨i, hit⟩, fun out =>
        local_disjoint inv.stackValid (by cases i <;> decide) p
          ⟨sourceRegion i ▸ hit, targetRegion ▸ out⟩⟩))))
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

theorem run_add {base : Val} {inv : Invocation base} {s : Cpu} (ready : AddReady inv s) :
    ∃ (events : List Event) (t : Cpu), LinkedReplay (familyAt base) inv.authority s events t ∧
      SerialEffect (addInvocation ready) events t := by
  obtain ⟨events, out, checked⟩ :=
    Secp256k1PointAdd.X86_64.execute_serial (addInvocation ready)
  exact ⟨events, out, embed_add (widen checked.run), checked⟩

end Discv5.Imported.Secp256k1PointMul.X86_64
