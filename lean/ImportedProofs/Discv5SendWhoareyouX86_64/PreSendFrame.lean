import ImportedProofs.Discv5SendWhoareyouX86_64.SendStage

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)

def preSendWrites (s : Cpu) (x : Val) : Prop :=
  (privateStack s).Contains x ∨ (regionSlice (scratchRegion s) 6776 87).Contains x ∨
    (regionSlice (scratchRegion s) 11016 152).Contains x

theorem Entry.queue_footprint {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) :
    ∀ x, (SendNative.queueRegion s actual).Contains x → ¬preSendWrites s x := by
  intro x queue wrote
  rcases wrote with stack | packet | header
  · exact entry.stackQueue _ ⟨stack, queue⟩
  · exact entry.scratchQueue _ ⟨regionSlice_inside _ _ _ entry.scratch
      (by change 6863 ≤ 65536; decide) _ packet, queue⟩
  · exact entry.scratchQueue _ ⟨regionSlice_inside _ _ _ entry.scratch
      (by change 11168 ≤ 65536; decide) _ header, queue⟩

theorem Entry.pointer_footprint {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) :
    ∀ x, (regionSlice (scratchRegion s) 16 8).Contains x → ¬preSendWrites s x := by
  intro x pointer wrote
  have fits : 16 + 8 ≤ (scratchRegion s).bytes := by change 24 ≤ 65536; decide
  rcases wrote with stack | packet | header
  · exact entry.stackScratch _ ⟨stack, regionSlice_inside _ _ _ entry.scratch fits _ pointer⟩
  · exact disjoint_slice entry.scratch fits (by change 6863 ≤ 65536; decide)
      (by change 24 ≤ 6776; decide) _ ⟨pointer, packet⟩
  · exact disjoint_slice entry.scratch fits (by change 11168 ≤ 65536; decide)
      (by change 24 ≤ 11016; decide) _ ⟨pointer, header⟩

theorem Entry.header_footprint {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (x : Val)
    (outside : ¬preSendWrites s x) :
    (Fragment.header.run s).mem.read x = s.mem.read x := by
  rw [header_memory s entry.running]
  apply header_outside
  · intro i member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    have low : i ≤ 48 := by rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have high : 8 ≤ i := by rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    by_contra! delta
    have position : (privateStack s).base + BitVec.ofNat 64 (1488 - i) = s.regs.get .rsp - BitVec.ofNat 64 i := by
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] <;> rfl
    have point := caller_region_contains_offset (privateStack s) (private_stack_valid entry.stack)
      (1488 - i + (x - (s.regs.get .rsp - BitVec.ofNat 64 i)).toNat) (by change _ < 1488; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, position, address_reconstruct] at point
    exact outside (.inl point)
  · intro i member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    have high : i ≤ 96 := by rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    by_contra! delta
    let span := regionSlice (scratchRegion s) 11016 152
    have valid := regionSlice_valid (scratchRegion s) 11016 152 entry.scratch
      (by change 11168 ≤ 65536; decide)
    have point := caller_region_contains_offset span valid
      (i + (x - (s.regs.get .rdi + 11016#64 + BitVec.ofNat 64 i)).toNat)
      (by change _ < 152; omega)
    have base : span.base = s.regs.get .rdi + 11016#64 := rfl
    rw [base, BitVec.ofNat_add, ← BitVec.add_assoc, address_reconstruct] at point
    exact outside (.inr (.inr point))

theorem Entry.preSend_call_frame {p : Program} {a : Authority} {actual : Nat} {s before : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (sp : before.regs.rsp = s.regs.rsp - 56#64) (target x : Val)
    (outside : ¬preSendWrites s x) :
    (called before target).mem.read x = before.mem.read x :=
  call_write_footprint entry.stack sp target x (fun h => outside (.inl
    (regionSlice_inside _ _ _ (private_stack_valid entry.stack) (by change 1432 ≤ 1488; decide) _ h)))

theorem Entry.preSend_copy_footprint {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    {branch : Callee} (kind : CopyBranch branch) {x : Val} (target : (copyTarget s branch).Contains x) :
    preSendWrites s x := by
  rcases kind with rfl | rfl | rfl
  · exact .inr (.inr (Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ entry.scratch
      (by decide) (by decide) (by change 11168 ≤ 65536; decide) _ target))
  · exact .inr (.inl (Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ entry.scratch
      (by decide) (by decide) (by change 6863 ≤ 65536; decide) _ target))
  · exact .inr (.inl (Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ entry.scratch
      (by decide) (by decide) (by change 6863 ≤ 65536; decide) _ target))

theorem Entry.preSend_copy_frame {p : Program} {a : Authority} {actual : Nat} {s before : Cpu}
    {challenge : Challenge} {branch : Callee} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge) (stage : CopyStage p (p.scope s actual) env tick branch before)
    (layout : CopyLayout s (called before p.copy) branch) (kind : CopyBranch branch)
    (sp : before.regs.rsp = s.regs.rsp - 56#64) (x : Val) (outside : ¬preSendWrites s x) :
    stage.result.mem.read x = before.mem.read x := by
  apply entry.copy_frame stage layout sp
  · intro h
    exact outside (.inl (regionSlice_inside _ _ _ (private_stack_valid entry.stack)
      (by change 1432 ≤ 1488; decide) x h))
  · exact fun h => outside (entry.preSend_copy_footprint kind h)

theorem Entry.mask_footprint {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (layout : MaskLayout s current)
    {x : Val} (owns : (wrapperScope p.ctr current 72 72).exclusive x) :
    preSendWrites s x := by
  change (wrapperAllocation current).Contains x ∨ (wrapperOutputRegion current 72).Contains x at owns
  rw [allocation_region layout, output_region layout] at owns
  rcases owns with stack | header
  · exact .inl (regionSlice_inside _ _ _ (private_stack_valid entry.stack)
      (by change 1432 ≤ 1488; decide) _ stack)
  · exact .inr (.inr (Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ entry.scratch
      (by decide) (by decide) (by change 11168 ≤ 65536; decide) _ header))

theorem Entry.iv_metadata_footprint {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (saved : SavedArguments s current) (live : current.ms = none) (x : Val)
    (outside : ¬(regionSlice (scratchRegion s) 6776 24).Contains x) :
    (Fragment.iv.run current).mem.read x = current.mem.read x := by
  rw [iv_memory current live]
  apply packet_outside
  intro j member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  change 8 ≤ (x - (current.regs.r15 + 6776#64 + BitVec.ofNat 64 j)).toNat
  rw [saved.ctx]
  by_contra! index
  have bound : j ≤ 16 := by rcases member with rfl | rfl | rfl <;> decide
  let packet := regionSlice (scratchRegion s) 6776 24
  have valid := regionSlice_valid (scratchRegion s) 6776 24 entry.scratch
    (by change 6800 ≤ 65536; decide)
  have point := caller_region_contains_offset packet valid
    (j + (x - (s.regs.rdi + 6776#64 + BitVec.ofNat 64 j)).toNat) (by change _ < 24; omega)
  have base : packet.base = s.regs.rdi + 6776#64 := rfl
  rw [base, BitVec.ofNat_add, ← BitVec.add_assoc, address_reconstruct] at point
  exact outside point

theorem Entry.iv_preSend_frame {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge) (stage : CopyTail p s current (p.scope s actual) env tick .iv .copyIV)
    (saved : SavedArguments s current) (live : current.ms = none) (x : Val) (outside : ¬preSendWrites s x) :
    stage.copy.result.mem.read x = current.mem.read x := by
  calc
    stage.copy.result.mem.read x = (Fragment.iv.run current).mem.read x :=
      entry.preSend_copy_frame stage.copy stage.layout (.inr (.inl rfl))
        (saved.fragment .iv live (.inr (.inl rfl))).sp _ outside
    _ = current.mem.read x := entry.iv_metadata_footprint saved live _ (fun h => outside (.inr (.inl
      (Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ entry.scratch
        (by decide) (by decide) (by change 6863 ≤ 65536; decide) _ h))))

theorem Entry.masked_preSend_frame {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge) (stage : CopyTail p s current (p.scope s actual) env tick .masked .copyMasked)
    (saved : SavedArguments s current) (live : current.ms = none) (x : Val) (outside : ¬preSendWrites s x) :
    stage.copy.result.mem.read x = current.mem.read x := by
  calc
    stage.copy.result.mem.read x = (Fragment.masked.run current).mem.read x :=
      entry.preSend_copy_frame stage.copy stage.layout (.inr (.inr rfl))
        (saved.fragment .masked live (.inr (.inr (.inl rfl)))).sp _ outside
    _ = current.mem.read x :=
      congrArg (fun (m : Mem) => m.read x) (masked_arguments current live).2.2.1

theorem Entry.preSend_exclusive {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) {x : Val} (writes : preSendWrites s x) :
    (p.scope s actual).exclusive x := by
  rcases writes with stack | packet | header
  · exact .inl stack
  · exact .inr (.inl (regionSlice_inside _ _ _ entry.scratch (by change 6863 ≤ 65536; decide) _ packet))
  · exact .inr (.inl (regionSlice_inside _ _ _ entry.scratch (by change 11168 ≤ 65536; decide) _ header))

end Discv5.SendWhoareyou.X86_64
