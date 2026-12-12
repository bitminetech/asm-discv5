import ImportedProofs.Discv5SendWhoareyouX86_64.PreSendFrame

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)
open Discv5.Reseed.X86_64 (read_word_congr)

def spillRegion (s : Cpu) : Region := regionSlice (privateStack s) 1440 48

theorem Entry.spill_inside {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (x : Val) (hit : (spillRegion s).Contains x) :
    (privateStack s).Contains x :=
  regionSlice_inside _ _ _ (private_stack_valid entry.stack) (by change 1488 ≤ 1488; decide) x hit

theorem Entry.spill_separate {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (off size : Nat) (fits : off + size ≤ 1440) :
    (regionSlice (privateStack s) off size).Disjoint (spillRegion s) :=
  disjoint_slice (private_stack_valid entry.stack) (by change _ ≤ 1488; omega)
    (by change 1488 ≤ 1488; decide) fits

theorem Entry.spill_words {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} {old new : Mem} (entry : Entry p a actual s challenge)
    (before : Spills s old)
    (unchanged : ∀ x, (spillRegion s).Contains x → new.read x = old.read x) :
    Spills s new := by
  have word (k : Nat) (hk : k = 8 ∨ k = 16 ∨ k = 24 ∨ k = 32 ∨ k = 40 ∨ k = 48) :
      new.readSize .q (s.regs.rsp - BitVec.ofNat 64 k) = old.readSize .q (s.regs.rsp - BitVec.ofNat 64 k) := by
    apply read_word_congr
    intro i hi
    apply unchanged
    have kLo : 8 ≤ k := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have kHi : k ≤ 48 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have valid := regionSlice_valid (privateStack s) 1440 48 (private_stack_valid entry.stack)
      (by change 1488 ≤ 1488; decide)
    have byte := caller_region_contains_offset (spillRegion s) valid (48 - k + i) (by change _ < 48; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at byte
    have atWord : (spillRegion s).base + BitVec.ofNat 64 (48 - k) = s.regs.rsp - BitVec.ofNat 64 k := by
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [spillRegion, regionSlice, privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [atWord] at byte
    exact byte
  exact ⟨(word 8 (by decide)).trans before.1, (word 16 (by decide)).trans before.2.1,
    (word 24 (by decide)).trans before.2.2.1, (word 32 (by decide)).trans before.2.2.2.1,
    (word 40 (by decide)).trans before.2.2.2.2.1, (word 48 (by decide)).trans before.2.2.2.2.2⟩

theorem Entry.header_spills {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) :
    Spills s (Fragment.header.run s).mem := by
  rw [header_memory s entry.running]
  apply entry.spill_words (saved_words s)
  intro x hit
  unfold maskMetadata
  let temp := s.regs.get .rdi + 11016#64
  have excludes (i : Nat) (h : i ≤ 96) : 8 ≤ (x - (temp + BitVec.ofNat 64 i)).toNat := by
    by_contra! delta
    have addr := caller_region_contains_offset (scratchRegion s) entry.scratch
      (11016 + i + (x - (temp + BitVec.ofNat 64 i)).toNat) (by change _ < 65536; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_add, ← BitVec.add_assoc] at addr
    change (scratchRegion s).Contains
      ((temp + BitVec.ofNat 64 i) + BitVec.ofNat 64 (x - (temp + BitVec.ofNat 64 i)).toNat) at addr
    rw [address_reconstruct] at addr
    exact entry.stackScratch x ⟨entry.spill_inside x hit, addr⟩
  have zero := excludes 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at zero
  have e8 := excludes 8 (by decide)
  have e16 := excludes 16 (by decide)
  have e80 := excludes 80 (by decide)
  have e88 := excludes 88 (by decide)
  have e96 := excludes 96 (by decide)
  dsimp only
  rw [write_byte_outside _ _ _ _ e88, write_byte_outside _ _ _ _ e80, write_byte_outside _ _ _ _ e96,
    write_byte_outside _ _ _ _ e8, write_byte_outside _ _ _ _ zero, write_byte_outside _ _ _ _ e16]

theorem Entry.copy_spills {p : Program} {a : Authority} {actual : Nat} {s before : Cpu}
    {challenge : Challenge} {branch : Callee} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge) (stage : CopyStage p (p.scope s actual) env tick branch before)
    (layout : CopyLayout s (called before p.copy) branch) (kind : CopyBranch branch)
    (sp : before.regs.rsp = s.regs.rsp - 56#64) (spills : Spills s before.mem) :
    Spills s stage.result.mem := by
  apply entry.spill_words spills
  intro x hit
  obtain ⟨_, _, _, _, inside⟩ := copy_geometries s kind entry.scratch entry.challenge.valid entry.slotScratch
  apply entry.copy_frame stage layout sp
  · exact fun h => entry.spill_separate 1424 8 (by decide) x ⟨h, hit⟩
  · exact fun h => entry.stackScratch x ⟨entry.spill_inside x hit, inside x h⟩

theorem Entry.iv_spills {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge) (stage : CopyTail p s current (p.scope s actual) env tick .iv .copyIV)
    (saved : SavedArguments s current) (live : current.ms = none) (spills : Spills s current.mem) :
    Spills s stage.copy.result.mem := by
  apply entry.copy_spills stage.copy stage.layout (.inr (.inl rfl))
    (saved.fragment .iv live (.inr (.inl rfl))).sp
  apply entry.spill_words spills
  intro x hit
  apply entry.iv_metadata_footprint saved live x
  intro packet
  exact entry.stackScratch _ ⟨entry.spill_inside x hit,
    regionSlice_inside _ _ _ entry.scratch (by change 6800 ≤ 65536; decide) _ packet⟩

theorem Entry.masked_spills {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge) (stage : CopyTail p s current (p.scope s actual) env tick .masked .copyMasked)
    (saved : SavedArguments s current) (live : current.ms = none) (spills : Spills s current.mem) :
    Spills s stage.copy.result.mem := by
  apply entry.copy_spills stage.copy stage.layout (.inr (.inr rfl))
    (saved.fragment .masked live (.inr (.inr (.inl rfl)))).sp
  rw [(masked_arguments current live).2.2.1]
  exact spills

theorem Entry.mask_spill_separate {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (layout : MaskLayout s current)
    (x : Val) (spill : (spillRegion s).Contains x) :
    ¬(wrapperScope p.ctr current 72 72).exclusive x := by
  intro h
  change (wrapperAllocation current).Contains x ∨ (wrapperOutputRegion current 72).Contains x at h
  rw [allocation_region layout, output_region layout] at h
  rcases h with frame | output
  · exact entry.spill_separate 0 1432 (by decide) x ⟨frame, spill⟩
  · exact entry.stackScratch _ ⟨entry.spill_inside x spill,
      regionSlice_inside _ _ _ entry.scratch (by change 11168 ≤ 65536; decide) _ output⟩

theorem Entry.send_local_spill_separate {p : Program} {a : Authority} {actual : Nat} {s child : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (layout : SendLayout s child)
    (x : Val) (spill : (spillRegion s).Contains x) :
    ¬Discv5.SendPacket.X86_64.LocalWrite child x := by
  unfold Discv5.SendPacket.X86_64.LocalWrite
  obtain ⟨stack, nested, _⟩ := send_stack_regions layout
  rw [stack, nested]
  rintro (frame | frame)
  · exact entry.spill_separate 1360 64 (by decide) x ⟨frame, spill⟩
  · exact entry.spill_separate 1296 64 (by decide) x ⟨frame, spill⟩

end Discv5.SendWhoareyou.X86_64
