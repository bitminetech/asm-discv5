import ImportedProofs.Discv5SendWhoareyouX86_64.CopyTail

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Copy.X86_64 (readBytes)
open Discv5.Reseed.X86_64 (read_word_congr)

theorem Entry.iv_bytes {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge) (stage : CopyTail p s current (p.scope s actual) env tick .iv .copyIV)
    (saved : SavedArguments s current) (live : current.ms = none)
    (slot : ∀ x, (challengeRegion s).Contains x → current.mem.read x = s.mem.read x) :
    readBytes stage.copy.result.mem (s.regs.rdi + 6800#64) 16 = challenge.iv.toList.map UInt8.toBitVec := by
  have sp := (saved.fragment .iv live (.inr (.inl rfl))).sp
  have sourceValid := regionSlice_valid (challengeRegion s) 72 16 entry.challenge.valid
    (by change 88 ≤ 136; decide)
  have wire := stage.copy.target_bytes stage.layout
  change readBytes stage.copy.result.mem (s.regs.rdi + 6800#64) 16 =
    Discv5.Copy.reference
      (readBytes (called (Fragment.iv.run current) p.copy).mem (s.regs.rsi + 72#64) 16) at wire
  rw [wire, Discv5.Copy.reference]
  apply List.ext_getElem
  · simp [readBytes_length]
  · intro i inside target
    have fit : i < 16 := by rwa [readBytes_length] at inside
    rw [readBytes_get _ _ _ _ fit]
    rw [List.getElem_map, Vector.getElem_toList]
    let x := s.regs.rsi + 72#64 + BitVec.ofNat 64 i
    have point := caller_region_contains_offset (copySource s .copyIV) sourceValid i fit
    have belongs := regionSlice_inside (challengeRegion s) 72 16 entry.challenge.valid
      (by change 88 ≤ 136; decide) x point
    have shared : (p.scope s actual).shared x := .inr (.inr (.inr (.inr (.inr (.inl belongs)))))
    have clean := entry.noAlias x shared
    have outStack : ¬(regionSlice (privateStack s) 1424 8).Contains x := fun hit =>
      clean (.inl (regionSlice_inside _ _ _ (private_stack_valid entry.stack)
        (by change 1432 ≤ 1488; decide) _ hit))
    calc
      (called (Fragment.iv.run current) p.copy).mem.read x = (Fragment.iv.run current).mem.read x :=
        call_write_footprint entry.stack sp p.copy x outStack
      _ = current.mem.read x := stage.serialFrame x clean
      _ = s.mem.read x := slot x belongs
      _ = challenge.iv[i].toBitVec := entry.challenge.iv ⟨i, fit⟩

theorem CopyTail.iv_append {p : Program} {s current : Cpu} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} (stage : CopyTail p s current scope env tick .iv .copyIV) :
    stage.copy.result.regs.rax = s.regs.rdi + 6816#64 := by
  have address := congrArg Discv5.Baseline.Region.base stage.layout.dst
  have size := congrArg Discv5.Baseline.Region.size stage.layout.dst
  change (called (Fragment.iv.run current) p.copy).regs.rdi = s.regs.rdi + 6800#64 at address
  change (called (Fragment.iv.run current) p.copy).regs.rdx.toNat = 16 at size
  have count : (called (Fragment.iv.run current) p.copy).regs.rdx = 16#64 :=
    BitVec.eq_of_toNat_eq size
  rw [stage.copy.returnValue, address, count, BitVec.add_assoc]
  rfl

theorem Entry.iv_scratch_frame {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge) (stage : CopyTail p s current (p.scope s actual) env tick .iv .copyIV)
    (saved : SavedArguments s current) (live : current.ms = none) (off width : Nat)
    (fits : off + width ≤ 65536) (apart : off + width ≤ 6776 ∨ 6816 ≤ off) (i : Nat) (inside : i < width) :
    stage.copy.result.mem.read (s.regs.rdi + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      current.mem.read (s.regs.rdi + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  let x := s.regs.rdi + BitVec.ofNat 64 off + BitVec.ofNat 64 i
  let untouched := regionSlice (scratchRegion s) off width
  have valid := regionSlice_valid (scratchRegion s) off width entry.scratch fits
  have point : untouched.Contains x := caller_region_contains_offset _ valid i inside
  have separate (a n : Nat) (bounds : a + n ≤ 6816) (lower : 6776 ≤ a)
      (hit : (regionSlice (scratchRegion s) a n).Contains x) : False := by
    have small : a + n ≤ (scratchRegion s).bytes := by change a + n ≤ 65536; omega
    rcases apart with left | right
    · exact disjoint_slice entry.scratch fits small (by omega : off + width ≤ a) x ⟨point, hit⟩
    · exact disjoint_slice entry.scratch small fits (by omega : a + n ≤ off) x ⟨hit, point⟩
  have inScratch := regionSlice_inside _ _ _ entry.scratch fits x point
  have stackClear (hit : (regionSlice (privateStack s) 1424 8).Contains x) : False :=
    entry.stackScratch _ ⟨regionSlice_inside _ _ _ (private_stack_valid entry.stack)
      (by change 1432 ≤ 1488; decide) x hit, inScratch⟩
  have unchanged := entry.copy_frame stage.copy stage.layout
    (saved.fragment .iv live (.inr (.inl rfl))).sp x stackClear (separate 6800 16 (by decide) (by decide))
  rw [unchanged, iv_memory current live]
  apply packet_outside
  intro j member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  change 8 ≤ (x - (current.regs.r15 + 6776#64 + BitVec.ofNat 64 j)).toNat
  rw [saved.ctx, BitVec.add_assoc, ← show BitVec.ofNat 64 6776 = 6776#64 from rfl, ← BitVec.ofNat_add]
  by_contra! delta
  have addr := caller_region_contains_offset (regionSlice (scratchRegion s) (6776 + j) 8)
    (regionSlice_valid _ _ _ entry.scratch (by change 6776 + j + 8 ≤ 65536; rcases member with rfl | rfl | rfl <;> decide)) _ delta
  change (regionSlice (scratchRegion s) (6776 + j) 8).Contains
    (s.regs.rdi + BitVec.ofNat 64 (6776 + j) +
      BitVec.ofNat 64 (x - (s.regs.rdi + BitVec.ofNat 64 (6776 + j))).toNat) at addr
  rw [Crypto.ARM64.Imported.address_reconstruct] at addr
  exact separate (6776 + j) 8 (by rcases member with rfl | rfl | rfl <;> decide) (by omega) addr

theorem Entry.iv_count {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge)
    (stage : CopyTail p s current (p.scope s actual) env tick .iv .copyIV)
    (saved : SavedArguments s current) (live : current.ms = none) :
    stage.copy.result.mem.readSize .q (s.regs.rdi + 6792#64) = 63#64 := by
  have same :
      stage.copy.result.mem.readSize .q (s.regs.rdi + 6792#64) =
        (Fragment.iv.run current).mem.readSize .q (s.regs.rdi + 6792#64) := by
    apply read_word_congr
    intro i inside
    have val := regionSlice_valid (scratchRegion s) 6792 8 entry.scratch (by change 6800 ≤ 65536; decide)
    have point := caller_region_contains_offset (regionSlice (scratchRegion s) 6792 8) val i inside
    apply entry.copy_frame stage.copy stage.layout (saved.fragment .iv live (.inr (.inl rfl))).sp
    · intro h
      exact entry.stackScratch _ ⟨regionSlice_inside _ _ _ (private_stack_valid entry.stack)
        (by change 1432 ≤ 1488; decide) _ h, regionSlice_inside _ _ _ entry.scratch (by change 6800 ≤ 65536; decide) _ point⟩
    · intro h
      exact disjoint_slice entry.scratch (afit := by change 6800 ≤ 65536; decide)
        (bfit := by change 6816 ≤ 65536; decide) (by change 6800 ≤ 6800; decide) _ ⟨point, h⟩
  rw [same]
  have count := packet_count current live
  change (Fragment.iv.run current).mem.readSize .q (current.regs.r15 + 6776#64 + 16#64) = 63#64 at count
  rw [saved.ctx, BitVec.add_assoc] at count
  exact count

theorem Entry.masked_scratch_frame {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge) (stage : CopyTail p s current (p.scope s actual) env tick .masked .copyMasked)
    (saved : SavedArguments s current) (live : current.ms = none) (off width : Nat)
    (fits : off + width ≤ 65536) (apart : off + width ≤ 6816 ∨ 6863 ≤ off) (i : Nat) (inside : i < width) :
    stage.copy.result.mem.read (s.regs.rdi + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      current.mem.read (s.regs.rdi + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  let x := s.regs.rdi + BitVec.ofNat 64 off + BitVec.ofNat 64 i
  have valid := regionSlice_valid (scratchRegion s) off width entry.scratch fits
  have point : (regionSlice (scratchRegion s) off width).Contains x := caller_region_contains_offset _ valid i inside
  have frame := (masked_arguments current live).2.2.1
  have unchanged (h : (regionSlice (privateStack s) 1424 8).Contains x) : False :=
    entry.stackScratch _ ⟨regionSlice_inside _ _ _ (private_stack_valid entry.stack)
      (by change 1432 ≤ 1488; decide) _ h, regionSlice_inside _ _ _ entry.scratch fits _ point⟩
  have target (h : (copyTarget s .copyMasked).Contains x) : False := by
    rcases apart with left | right
    · exact disjoint_slice entry.scratch fits (by change 6863 ≤ 65536; decide) left x ⟨point, h⟩
    · exact disjoint_slice entry.scratch (by change 6863 ≤ 65536; decide) fits right x ⟨h, point⟩
  calc
    stage.copy.result.mem.read x = (Fragment.masked.run current).mem.read x :=
      entry.copy_frame stage.copy stage.layout (saved.fragment .masked live (.inr (.inr (.inl rfl)))).sp x
        unchanged target
    _ = current.mem.read x := congrArg (fun (m : Mem) => m.read x) frame

theorem Entry.masked_wire {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} {env : Environment (p.scope s actual)} {tick : Nat}
    (entry : Entry p a actual s challenge) (stage : CopyTail p s current (p.scope s actual) env tick .masked .copyMasked)
    (saved : SavedArguments s current) (live : current.ms = none)
    (iv : readBytes current.mem (s.regs.rdi + 6800#64) 16 = challenge.iv.toList.map UInt8.toBitVec)
    (masked : readBytes current.mem (s.regs.rdi + 11120#64) 47 =
      challenge.maskedHeader.data.toList.map UInt8.toBitVec) :
    readBytes stage.copy.result.mem (s.regs.rdi + 6800#64) 63 =
      challenge.wireBytes.data.toList.map UInt8.toBitVec := by
  apply readBytes_wire _ _ _
  · rw [← iv]
    exact readBytes_congr_range _ _ _ _ (entry.masked_scratch_frame stage saved live 6800 16
      (by decide) (.inl (by decide)))
  · rw [BitVec.add_assoc, show 6800#64 + 16#64 = 6816#64 from rfl]
    have wire := stage.copy.target_bytes stage.layout
    change readBytes stage.copy.result.mem (s.regs.rdi + 6816#64) 47 =
      Discv5.Copy.reference
        (readBytes (called (Fragment.masked.run current) p.copy).mem (s.regs.rdi + 11120#64) 47) at wire
    rw [wire, Discv5.Copy.reference, ← masked]
    apply readBytes_congr_range
    intro i inside
    let x := s.regs.rdi + 11120#64 + BitVec.ofNat 64 i
    have point : (scratchRegion s).Contains x := by
      change (scratchRegion s).Contains (s.regs.rdi + BitVec.ofNat 64 11120 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact entry.scratch_byte _ (by omega)
    exact (entry.call_scratch (saved.fragment .masked live (.inr (.inr (.inl rfl)))).sp p.copy x point).trans
      (congrArg (fun (m : Mem) => m.read x) (masked_arguments current live).2.2.1)

end Discv5.SendWhoareyou.X86_64
