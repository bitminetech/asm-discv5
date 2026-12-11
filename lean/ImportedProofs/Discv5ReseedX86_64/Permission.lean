import ImportedProofs.Discv5ReseedX86_64.Entry

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem child_frameBase (base destination : Val) (s : Cpu) (live : s.ms = none) :
    frameBase (child base destination s) = (privateStack s).base := by
  obtain ⟨_, _, stack, _, _⟩ := child_regs base destination s live
  unfold frameBase privateStack
  rw [stack, return_base]
  simp [BitVec.sub_sub]

theorem child_private (base destination : Val) (s : Cpu) (live : s.ms = none)
    : Within (privateStack s) (Region.mk (frameBase (child base destination s)) 504) := by
  rw [child_frameBase _ _ _ live]
  constructor
  intro p inside
  change (privateStack s).base.toNat ≤ p.toNat ∧ p.toNat < (privateStack s).base.toNat + 504 at inside
  change (privateStack s).base.toNat ≤ p.toNat ∧ p.toNat < (privateStack s).base.toNat + 664
  omega

theorem call_protected (base destination : Val) (s : Cpu) (live : s.ms = none)
    (sp : 664 ≤ (s.regs.get .rsp).toNat) (p : Val)
    (inside : (callBorrow destination (child base destination s) 88).protected p) :
    (scope base destination s).protected p := by
  have geo := geometry s sp
  obtain ⟨_, _, stack, input, output⟩ := child_regs base destination s live
  rcases inside with (atInput | atImage | atReturn) | (atOutput | atStack)
  · exact Or.inr (Or.inl (geo.inputInside.contained _ (by simpa only [inputRegion, input] using atInput)))
  · exact Or.inl (Or.inr (Or.inl atImage))
  · exact Or.inr (Or.inl (geo.returnInside.contained _ (by simpa only [stack] using atReturn)))
  · exact Or.inr (Or.inr (by simpa only [outputRegion, output, keyRegion] using atOutput))
  · exact Or.inr (Or.inl ((child_private base destination s live).contained _ atStack))

theorem call_exclusive (base destination : Val) (s : Cpu) (live : s.ms = none)
    (p : Val)
    (inside : (callBorrow destination (child base destination s) 88).exclusive p) :
    (scope base destination s).exclusive p := by
  obtain ⟨_, _, _, _, output⟩ := child_regs base destination s live
  rcases inside with atOutput | atStack
  · exact Or.inr (by simpa only [outputRegion, output, keyRegion] using atOutput)
  · exact Or.inl ((child_private base destination s live).contained _ atStack)

theorem child_permission (base destination : Val) (branch : UInt32) (s : Cpu)
    (authority : Authority) (entry : Entry base destination branch s authority) :
    PermissionEntry destination (child base destination s) (message s) 88 authority := by
  have sp := entry.stackBelow
  have geo := geometry s sp
  have original := source_outside _ _ _ _ _ entry
  have asProtect := call_protected base destination s entry.live sp
  have asExclusive := call_exclusive base destination s entry.live
  obtain ⟨live, pc, stack, input, output⟩ := child_regs base destination s entry.live
  obtain ⟨sz, off, len⟩ := child_fields base destination s entry.live original
  have inputDef : inputRegion (child base destination s) 88 = ⟨locals s, 88⟩ := by
    unfold inputRegion
    rw [input]
  have outputDef : outputRegion (child base destination s) = keyRegion s := by
    unfold outputRegion keyRegion
    rw [output]
  have stackDef : stackRegion (child base destination s) = ⟨(privateStack s).base, 512⟩ := by
    unfold stackRegion
    rw [child_frameBase _ _ _ entry.live]
  have localNat := local_base_nat s sp
  have callNat := child_stack_nat s sp
  refine
    { live := live, pc := pc, loaded := ?_, layout := message_layout s, size64 := by change 88 < 2^64; decide,
      accessible := by change 88 ≤ 88; decide, bound := by rw [message_size]; decide,
      stackAligned := ?_, inputAligned := ?_, inputValid := inputDef ▸ geo.inputValid,
      outputValid := outputDef ▸ entry.keyValid, stackValid := stackDef ▸ geo.callStackValid,
      imageValid := entry.imageValid, inputStack := ?_, imageStack := ?_, stackOutput := ?_,
      imageOutput := ?_, inputOutput := ?_, imageCanonical := ?_, returnCanonical := ?_,
      sizeWord := sz, offsetWord := off, countWord := len,
      bytes := child_message_byte base destination s entry.live original,
      canonicalData := fun p h => entry.canonical p (asProtect p h),
      readable := fun p h => entry.readable p (asProtect p (callRead_protected h)),
      writable := fun p h => entry.writable p (asExclusive p h), executable := ?_ }
  · intro i bound
    have inCode := caller_region_contains_offset _ entry.imageValid i bound
    change (imageRegion destination).Contains (destination + BitVec.ofNat 64 i) at inCode
    rw [child_mem_outside base destination s sp _ (fun h => entry.stackChild _ ⟨h,inCode⟩)]
    exact entry.childLoaded i bound
  · rw [stack, callNat]
    have := entry.stackAligned
    omega
  · rw [input, localNat]
    have := entry.stackAligned
    omega
  · rw [inputDef, stackDef]
    exact geo.callStackInput
  · rw [stackDef]
    exact fun p ⟨h, j⟩ => entry.stackChild p ⟨geo.callStackInside.contained p j,h⟩
  · rw [stackDef, outputDef]
    exact fun p ⟨h, j⟩ => entry.stackKey p ⟨geo.callStackInside.contained p h,j⟩
  · rw [outputDef]
    exact fun p ⟨h, j⟩ => entry.keyChild p ⟨j, h⟩
  · rw [inputDef, outputDef]
    exact fun p ⟨h,j⟩ => entry.stackKey p ⟨geo.inputInside.contained p h,j⟩
  · exact fun p h => entry.canonical p (Or.inl (Or.inr (Or.inl h)))
  · rw [stack, child_return]
    have atReturn : (wrapperRegion base).Contains (base + 132#64) :=
      caller_region_contains_offset _ entry.wrapperValid 132 (by change 132 < 147; decide)
    exact entry.canonical _ (Or.inl (Or.inl atReturn))
  · intro i bound
    apply entry.executable
    exact Or.inr (caller_region_contains_offset _ entry.imageValid i
      (Nat.lt_of_lt_of_le bound (by decide +kernel : codeEnd ≤ Crypto.X86_64.image.size)))

theorem child_serial (base destination : Val) (branch : UInt32) (s : Cpu)
    (authority : Authority) (entry : Entry base destination branch s authority) :
    ∃ out events, NativeSerial destination (child base destination s) out (message s) 88 authority events :=
  Crypto.X86_64.sha256.equal.referenceAndSafety.2 destination (child base destination s) (message s)
    88 authority (child_permission base destination branch s authority entry)

end Discv5.Reseed.X86_64
