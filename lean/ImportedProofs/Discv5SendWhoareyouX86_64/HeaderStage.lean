import ImportedProofs.Discv5SendWhoareyouX86_64.CopyStage

namespace Discv5.SendWhoareyou.X86_64

set_option maxRecDepth 16384

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid EncodedByteList)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Copy.X86_64 (readBytes)
open Discv5.Reseed.X86_64 (read_word_congr)

theorem CopyStage.forward {p : Program} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {branch : Callee} {pre : Cpu}
    (stage : CopyStage p scope env tick branch pre) :
    stage.result.flags.df = pre.flags.df := by
  have df := congrArg (fun x : Cpu => x.flags.df) stage.kept
  exact df

theorem Entry.copy_frame {p : Program} {a : Authority} {actual : Nat} {s before : Cpu}
    {challenge : Challenge} {branch : Callee} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge) (stage : CopyStage p (p.scope s actual) env tick branch before)
    (layout : CopyLayout s (called before p.copy) branch)
    (sp : before.regs.rsp = s.regs.rsp - 56#64) (x : Val)
    (stack : ¬(regionSlice (privateStack s) 1424 8).Contains x)
    (target : ¬(copyTarget s branch).Contains x) :
    stage.result.mem.read x = before.mem.read x := by
  have outside : ¬(Discv5.Copy.X86_64.destination (called before p.copy)).Contains x := by
    rw [layout.dst]
    exact target
  exact (stage.frame x outside).trans (call_write_footprint entry.stack sp p.copy x stack)

theorem CopyStage.target_bytes {p : Program} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {branch : Callee} {s before : Cpu}
    (stage : CopyStage p scope env tick branch before)
    (layout : CopyLayout s (called before p.copy) branch) :
    readBytes stage.result.mem (copyTarget s branch).base (copyTarget s branch).bytes =
      Discv5.Copy.reference
        (readBytes (called before p.copy).mem (copySource s branch).base (copySource s branch).bytes) := by
  have dstBase := congrArg Discv5.Baseline.Region.base layout.dst
  have dstSize := congrArg Discv5.Baseline.Region.size layout.dst
  have srcBase := congrArg Discv5.Baseline.Region.base layout.src
  have srcSize := congrArg Discv5.Baseline.Region.size layout.src
  change (called before p.copy).regs.rdi = (copyTarget s branch).base at dstBase
  change (called before p.copy).regs.rdx.toNat = (copyTarget s branch).bytes at dstSize
  change (called before p.copy).regs.rsi = (copySource s branch).base at srcBase
  change (called before p.copy).regs.rdx.toNat = (copySource s branch).bytes at srcSize
  conv_lhs => rw [← dstBase, ← dstSize]
  conv_rhs => rw [← srcBase, ← srcSize]
  exact stage.bytes

theorem Entry.header_copy_bytes {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge)
    (stage : CopyStage p (p.scope s actual) env tick .copyHeader (Fragment.header.run s))
    (layout : CopyLayout s (called (Fragment.header.run s) p.copy) .copyHeader)
    (sp : (Fragment.header.run s).regs.rsp = s.regs.rsp - 56#64)
    (fragment : ∀ x, ¬(p.scope s actual).exclusive x →
      (Fragment.header.run s).mem.read x = s.mem.read x) :
    readBytes stage.result.mem (s.regs.rdi + 11016#64 + 24#64) 47 =
      challenge.headerBytes.map UInt8.toBitVec := by
  have sourceValid := regionSlice_valid (challengeRegion s) 88 47 entry.challenge.valid
    (by change 135 ≤ 136; decide)
  have eq : readBytes (called (Fragment.header.run s) p.copy).mem (s.regs.rsi + 88#64) 47 =
      readBytes s.mem (s.regs.rsi + 88#64) 47 := by
    apply readBytes_congr_range
    intro i inside
    have point := caller_region_contains_offset (copySource s .copyHeader) sourceValid i inside
    have slot := regionSlice_inside (challengeRegion s) 88 47 entry.challenge.valid
      (by change 135 ≤ 136; decide) _ point
    have shared : (p.scope s actual).shared (s.regs.rsi + 88#64 + BitVec.ofNat 64 i) :=
      .inr (.inr (.inr (.inr (.inr (.inl slot)))))
    have outside : ¬(regionSlice (privateStack s) 1424 8).Contains
        (s.regs.rsi + 88#64 + BitVec.ofNat 64 i) :=
      fun h => entry.noAlias _ shared (.inl (regionSlice_inside _ _ _ (private_stack_valid entry.stack)
        (by change 1432 ≤ 1488; decide) _ h))
    exact (call_write_footprint entry.stack sp p.copy _ outside).trans
      (fragment _ (entry.noAlias _ shared))
  have bytes := stage.target_bytes layout
  change readBytes stage.result.mem (s.regs.rdi + 11040#64) 47 =
    Discv5.Copy.reference (readBytes (called (Fragment.header.run s) p.copy).mem
       (s.regs.rsi + 88#64) 47) at bytes
  rw [eq, entry.challenge.header] at bytes
  rw [BitVec.add_assoc]
  exact bytes

theorem Entry.header_metadata_word {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge)
    (stage : CopyStage p (p.scope s actual) env tick .copyHeader (Fragment.header.run s))
    (layout : CopyLayout s (called (Fragment.header.run s) p.copy) .copyHeader)
    (sp : (Fragment.header.run s).regs.rsp = s.regs.rsp - 56#64) (off : Nat)
    (fits : off + 8 ≤ 65536) (apart : off + 8 ≤ 11040 ∨ 11087 ≤ off) :
    stage.result.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off) =
      (maskMetadata s).readSize .q (s.regs.rdi + BitVec.ofNat 64 off) := by
  rw [← header_memory s entry.running]
  apply read_word_congr
  intro i inside
  have segment := regionSlice_valid (scratchRegion s) off 8 entry.scratch fits
  have point := caller_region_contains_offset (regionSlice (scratchRegion s) off 8)
    segment i inside
  apply entry.copy_frame stage layout sp
  · intro hit
    exact entry.stackScratch _ ⟨regionSlice_inside _ _ _ (private_stack_valid entry.stack)
      (by change 1432 ≤ 1488; decide) _ hit, regionSlice_inside _ _ _ entry.scratch fits _ point⟩
  · intro hit
    rcases apart with left | right
    · exact disjoint_slice entry.scratch fits (by change 11087 ≤ 65536; decide) left _ ⟨point, hit⟩
    · exact disjoint_slice entry.scratch (by change 11087 ≤ 65536; decide) fits right _ ⟨hit, point⟩

theorem Entry.header_encoded {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge)
    (stage : CopyStage p (p.scope s actual) env tick .copyHeader (Fragment.header.run s))
    (layout : CopyLayout s (called (Fragment.header.run s) p.copy) .copyHeader)
    (sp : (Fragment.header.run s).regs.rsp = s.regs.rsp - 56#64)
    (fragment : ∀ x, ¬(p.scope s actual).exclusive x →
      (Fragment.header.run s).mem.read x = s.mem.read x) :
    EncodedByteList (byteView stage.result.mem) (inputBuffer s).base (headerList challenge) ∧
      stage.result.mem.readSize .q (maskBuffer s).base = 72#64 := by
  obtain ⟨cap, offset, size, outCap, _, _⟩ := metadata_projection s
  change (maskMetadata s).readSize .q (s.regs.rdi + BitVec.ofNat 64 11016) = 72#64 at cap
  change (maskMetadata s).readSize .q (s.regs.rdi + 11016#64 + 8#64) = 24#64 at offset
  change (maskMetadata s).readSize .q (s.regs.rdi + 11016#64 + 16#64) = 47#64 at size
  change (maskMetadata s).readSize .q (s.regs.rdi + 11016#64 + 80#64) = 72#64 at outCap
  rw [BitVec.add_assoc] at offset size outCap
  have inputAddress : (inputBuffer s).base = s.regs.rdi + 11016#64 := rfl
  have outputAddress : (maskBuffer s).base = s.regs.rdi + 11096#64 := rfl
  rw [inputAddress, outputAddress]
  apply And.intro
  · apply encoded_header
    · exact (entry.header_metadata_word stage layout sp 11016 (by decide +kernel) (.inl (by decide +kernel))).trans cap
    · rw [BitVec.add_assoc]
      exact (entry.header_metadata_word stage layout sp 11024 (by decide +kernel) (.inl (by decide +kernel))).trans offset
    · rw [BitVec.add_assoc]
      exact (entry.header_metadata_word stage layout sp 11032 (by decide +kernel) (.inl (by decide +kernel))).trans size
    · exact entry.header_copy_bytes stage layout sp fragment
  · exact (entry.header_metadata_word stage layout sp 11096 (by decide +kernel) (.inr (by decide +kernel))).trans outCap

end Discv5.SendWhoareyou.X86_64
