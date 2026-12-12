import ImportedProofs.Discv5SendWhoareyouX86_64.Arguments

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

def borrow (s : Cpu) (base copy ctr send : Val) (capacity : Nat) : BorrowScope where
  shared p := (⟨base, extent⟩ : Region).Contains p ∨
    (⟨copy, 9⟩ : Region).Contains p ∨ codeBytes ctr p ∨ (literalRegion ctr).Contains p ∨
    (∃ r ∈ SendNative.codeRegions send, r.Contains p) ∨ (challengeRegion s).Contains p ∨
    (returnRegion s).Contains p
  exclusive p := (privateStack s).Contains p ∨ (scratchRegion s).Contains p ∨
    (SendNative.queueRegion s capacity).Contains p

theorem caller_code {s : Cpu} {base copy ctr send : Val} {capacity : Nat}
    (loaded : (⟨base, extent⟩ : Region).Valid) :
    ∀ i < extent, (borrow s base copy ctr send capacity).shared (base + BitVec.ofNat 64 i) :=
  fun i inside => .inl (caller_region_contains_offset ⟨base, extent⟩ loaded i inside)

theorem call_access {original s : Cpu} {call : Callee} {base copy ctr send : Val} {edges : CallWords}
    {capacity : Nat} (entry : CallEntry call base copy ctr send edges s)
    (sp : s.regs.rsp = original.regs.rsp - 56#64) (stack : StackLoan original)
    (code : (⟨base, extent⟩ : Region).Valid) :
    CallAccess (borrow original base copy ctr send capacity)
      (ReportedAccess (CallEvent call base copy ctr send s).1 (CallEvent call base copy ctr send s).2.1
        (CallEvent call base copy ctr send s).2.2) := by
  have fit : call.site + 5 ≤ extent := by cases call <;> decide +kernel
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro p (⟨i, hi, equal⟩ | ⟨access, present, reads, _⟩)
    · change i < 5 at hi
      change p = s.rip + BitVec.ofNat 64 i at equal
      rw [entry.position, BitVec.add_assoc, ← BitVec.ofNat_add] at equal
      rw [equal]
      exact .inl (caller_code code (call.site + i) (by omega))
    · change access ∈ [⟨true, s.regs.get .rsp - 8#64, 8⟩] at present
      obtain rfl := List.mem_singleton.mp present
      contradiction
  · rintro p ⟨access, present, _, i, hi, equal⟩
    change access ∈ [⟨true, s.regs.get .rsp - 8#64, 8⟩] at present
    obtain rfl := List.mem_singleton.mp present
    change i < 8 at hi
    change p = s.regs.rsp - 8#64 + BitVec.ofNat 64 i at equal
    have address := caller_region_contains_offset (privateStack original) (private_stack_valid stack)
      (1424 + i) (by change 1424 + i < 1488; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at address
    have actionSP : (privateStack original).base + BitVec.ofNat 64 1424 = s.regs.rsp - 8#64 := by
      simp [privateStack, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [actionSP, ← equal] at address
    exact .inl address

theorem borrow_copy {original child : Cpu} {copy ctr send base : Val} {branch : Callee} {capacity : Nat}
    (layout : CopyLayout original child branch) (branchKind : CopyBranch branch)
    (atPC : child.rip = copy)
    (stack : StackLoan original) (scratch : (scratchRegion original).Valid)
    (slot : (challengeRegion original).Valid)
    (distinct : (challengeRegion original).Disjoint (scratchRegion original)) :
    let scope := borrow original base copy ctr send capacity
    (∀ p, (Discv5.Copy.X86_64.code child).Contains p → scope.protected p) ∧
    (∀ p, (Discv5.Copy.X86_64.source child).Contains p → scope.protected p) ∧
    (∀ p, (Discv5.Copy.X86_64.stack child).Contains p → scope.protected p) ∧
    (∀ p, (Discv5.Copy.X86_64.destination child).Contains p → scope.exclusive p) := by
  obtain ⟨_, _, _, inputs, output⟩ := copy_geometries original branchKind scratch slot distinct
  have stackInside := (call_stack_slice stack layout.stack).2
  refine ⟨?_, ?_, fun p h => .inr (.inl (stackInside p h)), ?_⟩
  · intro p h
    change (⟨child.rip, 9⟩ : Region).Contains p at h
    rw [atPC] at h
    exact .inl (.inr (.inl h))
  · intro p h
    rw [layout.src] at h
    rcases inputs p h with inSlot | inScratch
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl inSlot))))))
    · exact .inr (.inr (.inl inScratch))
  · intro p h
    rw [layout.dst] at h
    exact .inr (.inl (output p h))

theorem borrow_mask {original child : Cpu} {base copy ctr send : Val} {capacity : Nat}
    (layout : MaskLayout original child) (stack : StackLoan original)
    (scratch : (scratchRegion original).Valid) (slot : (challengeRegion original).Valid) :
    (∀ p, (wrapperScope ctr child 72 72).protected p → (borrow original base copy ctr send capacity).protected p) ∧
    (∀ p, (wrapperScope ctr child 72 72).exclusive p → (borrow original base copy ctr send capacity).exclusive p) := by
  have exclusive (p : Val) (inside : (wrapperScope ctr child 72 72).exclusive p) :
      (borrow original base copy ctr send capacity).exclusive p := by
    change (wrapperAllocation child).Contains p ∨ (wrapperOutputRegion child 72).Contains p at inside
    rw [allocation_region layout, output_region layout] at inside
    rcases inside with stackBytes | outputBytes
    · exact .inl (regionSlice_inside _ _ _ (private_stack_valid stack)
        (by change 0 + 1432 ≤ 1488; decide) p stackBytes)
    · exact .inr (.inl (regionSlice_inside _ _ _ scratch (by change 11096 + 72 ≤ 65536; decide) p outputBytes))
  refine ⟨?_, exclusive⟩
  rintro p (shared | inside)
  · change (expandKeyRegion child).Contains p ∨ (ctrCounterRegion child).Contains p ∨
      (wrapperInputRegion child 72).Contains p ∨ codeBytes ctr p ∨ (literalRegion ctr).Contains p at shared
    rw [key_region layout, counter_region layout, input_region layout] at shared
    rcases shared with key | counter | input | code | literal
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl (regionSlice_inside _ _ _ slot
        (by change 0 + 16 ≤ 136; decide) p key)))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl (regionSlice_inside _ _ _ slot
        (by change 72 + 16 ≤ 136; decide) p counter)))))))
    · exact .inr (.inr (.inl (regionSlice_inside _ _ _ scratch (by change 11016 + 72 ≤ 65536; decide) p input)))
    · exact .inl (.inr (.inr (.inl code)))
    · exact .inl (.inr (.inr (.inr (.inl literal))))
  · exact .inr (exclusive p inside)

end Discv5.SendWhoareyou.X86_64
