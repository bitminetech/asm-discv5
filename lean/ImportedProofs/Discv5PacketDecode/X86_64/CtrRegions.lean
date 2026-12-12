import ImportedProofs.Discv5PacketDecode.X86_64.CtrLayout

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline Crypto.AES128CTR.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Poly1305.X86_64 (Readable Writable)

private theorem narrowed_read {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (right : Readable a p) (held : (wrapperScope base s 520 520).protected p) :
    Readable (ctrAuthority base s a) p :=
  ⟨right.1, right.2, held⟩

private theorem narrowed_write {base : Val} {s : Cpu} {a : Authority} {p : Val}
    (right : Writable a p) (held : (wrapperScope base s 520 520).exclusive p) :
    Writable (ctrAuthority base s a) p :=
  ⟨right.1, right.2, held⟩

set_option maxHeartbeats 4000000 in
theorem Entry.ctr_regions {p : Program} {a : Authority} {initial child : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (placed : CtrPointers initial child)
    (inputRoom : (child.mem.readSize .q (child.regs.get .rdx + 8#64)).toNat +
      (wrapperInputCount child).toNat ≤ 520)
    (outputRoom : (wrapperOutputCapacity child).toNat ≤ 520) :
    WrapperCallRegions p.ctr (ctrAuthority p.ctr child a) child 520 520 := by
  have stack := entry.stack_valid
  have validInput : (wrapperInputRegion child 520).Valid :=
    placed.inputRegion ▸ regionSlice_valid _ _ _ stack (by simp [stackRegion])
  have validOutput : (wrapperOutputRegion child 520).Valid :=
    placed.outputRegion ▸ regionSlice_valid _ _ _ stack (by simp [stackRegion])
  have validFrame : (wrapperFrameRegion child).Valid :=
    placed.frame ▸ regionSlice_valid _ _ _ stack (by simp [stackRegion])
  have validAllocation : (wrapperAllocation child).Valid :=
    placed.allocation ▸ regionSlice_valid _ _ _ stack (by simp [stackRegion])
  have validKey : (expandKeyRegion child).Valid :=
    placed.keyRegion ▸ regionSlice_valid _ _ _ entry.nodePlaced (by simp [nodeIdRegion])
  have validCounter : (ctrCounterRegion child).Valid :=
    placed.counterRegion ▸ regionSlice_valid _ _ _ entry.headerPlaced (by simp [headerRegion])
  have input (x) (h : (wrapperInputRegion child 520).Contains x) : (stackRegion initial).Contains x :=
    regionSlice_inside _ _ _ stack (by simp [stackRegion]) x (placed.inputRegion ▸ h)
  have output (x) (h : (wrapperOutputRegion child 520).Contains x) : (stackRegion initial).Contains x :=
    regionSlice_inside _ _ _ stack (by simp [stackRegion]) x (placed.outputRegion ▸ h)
  have allocation (x) (h : (wrapperAllocation child).Contains x) : (stackRegion initial).Contains x :=
    regionSlice_inside _ _ _ stack (by simp [stackRegion]) x (placed.allocation ▸ h)
  have frameIn (x) (h : (wrapperFrameRegion child).Contains x) : (wrapperAllocation child).Contains x := by
    rw [placed.frame] at h
    rw [placed.allocation]
    have frameEq : regionSlice (stackRegion initial) 664 768 =
        regionSlice (regionSlice (stackRegion initial) 0 1432) 664 768 := by
      simp [regionSlice]
    exact regionSlice_inside _ _ _ (placed.allocation ▸ validAllocation) (by simp [regionSlice]) x (frameEq ▸ h)
  have key (x) (h : (expandKeyRegion child).Contains x) : (nodeIdRegion initial).Contains x :=
    regionSlice_inside _ _ _ entry.nodePlaced (by simp [nodeIdRegion]) x (placed.keyRegion ▸ h)
  have counter (x) (h : (ctrCounterRegion child).Contains x) : (headerRegion initial).Contains x :=
    regionSlice_inside _ _ _ entry.headerPlaced (by simp [headerRegion]) x (placed.counterRegion ▸ h)
  have literalShared (x) (h : (literalRegion p.ctr).Contains x) : (p.scope initial packet.size).shared x :=
    .inr (.inr (.inr (.inr (.inl h))))
  have allocationRead (x) (h : (wrapperAllocation child).Contains x) :
      Readable (ctrAuthority p.ctr child a) x :=
    narrowed_read (entry.read x (.inr (.inr (allocation x h)))) (.inr (.inl h))
  have allocationWrite (x) (h : (wrapperAllocation child).Contains x) :
      Writable (ctrAuthority p.ctr child a) x :=
    narrowed_write (entry.write x (.inr (allocation x h))) (.inl h)
  have outputWrite (x) (h : (wrapperOutputRegion child 520).Contains x) :
      Writable (ctrAuthority p.ctr child a) x :=
    narrowed_write (entry.write x (.inr (output x h))) (.inr h)
  refine ⟨⟨⟨validInput, validOutput, validFrame, by decide, by decide, ?_, ?_, ?_, ?_,
    fun x h => allocationRead x (frameIn x h), fun x h => allocationWrite x (frameIn x h)⟩,
    validAllocation, allocationRead, allocationWrite, validKey, ?_, validCounter, ?_,
    inputRoom, outputRoom, outputWrite, ⟨entry.literalsPlaced, ?_, ?_⟩⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [placed.frame, placed.inputRegion]
    exact regionSlices_disjoint _ _ _ _ _ stack (by decide) (by simp [stackRegion])
  · rw [placed.frame, placed.outputRegion]
    exact regionSlices_disjoint _ _ _ _ _ stack (by decide) (by simp [stackRegion])
  · intro x h
    exact narrowed_read (entry.read x (.inr (.inr (input x h)))) (.inl (.inr (.inr (.inl h))))
  · intro x h
    exact narrowed_read (entry.read x (.inr (.inr (output x h)))) (.inr (.inr h))
  · intro x h
    exact narrowed_read (entry.read x (.inl (.inr (.inl (key x h))))) (.inl (.inl h))
  · intro x h
    exact narrowed_read (entry.read x (.inr (.inl (counter x h)))) (.inl (.inr (.inl h)))
  · intro x h
    exact narrowed_read (entry.read x (.inl (literalShared x h)))
      (.inl (.inr (.inr (.inr (.inr h)))))
  · intro x h writable
    exact entry.apart x (literalShared x h) (entry.authorityScope.write x writable.1)
  · rw [placed.allocation, placed.inputRegion]
    exact regionSlices_disjoint _ _ _ _ _ stack (by decide) (by simp [stackRegion])
  · rw [placed.allocation, placed.outputRegion]
    exact regionSlices_disjoint _ _ _ _ _ stack (by decide) (by simp [stackRegion])
  · intro x h
    exact entry.apart x (.inr (.inl (key x h.2))) (.inr (allocation x h.1))
  · intro x h
    exact entry.stackHeader x ⟨allocation x h.1, counter x h.2⟩
  · intro x h
    exact entry.apart x (literalShared x h.2) (.inr (allocation x h.1))
  · rw [placed.inputRegion, placed.outputRegion]
    exact regionSlices_disjoint _ _ _ _ _ stack (by decide) (by simp [stackRegion])
  · intro x h
    exact entry.stackHeader x ⟨output x h.2, counter x h.1⟩
  · intro x h
    exact entry.apart x (literalShared x h.2) (.inr (output x h.1))

end Discv5.PacketDecode.X86_64
