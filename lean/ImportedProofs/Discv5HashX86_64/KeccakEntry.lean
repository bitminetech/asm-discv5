import ImportedProofs.Discv5HashX86_64.ByteList

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline Crypto.Keccak256 Crypto.Keccak256.X86_64
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

structure KeccakPlacement (base : Val) (cpu : Cpu) (message : Crypto.Reference.ByteList)
    (extent : Nat) : Prop where
  inputValid : (callMemory base cpu extent).input.Valid
  frameValid : (callMemory base cpu extent).frame.Valid
  digestValid : (callMemory base cpu extent).digest.Valid
  imageValid : (callMemory base cpu extent).image.Valid
  inputDisjoint : (callMemory base cpu extent).input.Disjoint (callMemory base cpu extent).frame
  digestDisjoint : (callMemory base cpu extent).digest.Disjoint (callMemory base cpu extent).frame
  digestImage : (callMemory base cpu extent).digest.Disjoint (callMemory base cpu extent).image
  frameImage : (callMemory base cpu extent).frame.Disjoint (callMemory base cpu extent).image
  digestInput : (callMemory base cpu extent).digest.Disjoint (callMemory base cpu extent).input
  inputAligned : (cpu.regs.get .rdi).toNat % 8 = 0
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  stackCapacity : 488 ≤ (cpu.regs.get .rsp).toNat
  canonicalAddresses : ∀ p, (callMemory base cpu extent).scope.protected p → canonical p = true
  layout : message.WellFormed
  extentFits : message.size ≤ extent
  sizeFits : message.size < 2^64

theorem keccak_from_placement {base : Val} {cpu : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    (placement : KeccakPlacement base cpu message extent)
    (atEntry : cpu.rip = base) (live : cpu.ms = none) (forward : cpu.flags.df = false)
    (input : EncodedByteList (byteView cpu.mem) (cpu.regs.get .rdi) message)
    (image : loaded base cpu)
    (constants : ∀ i : Fin ROUNDS, cpu.mem.readSize .q (wordAddress (base + 0x700#64) i.val) = RC[i].toBitVec)
    (link : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true) :
    RawKeccakEntry base cpu message extent := by
  let memory := callMemory base cpu extent
  have endInput := placement.inputValid
  change (cpu.regs.get .rdi).toNat + extent ≤ 2^64 at endInput
  have ⟨headerSize, _, offsetFits, payloadFits⟩ := placement.layout
  have total := placement.extentFits
  have payloadEnd : message.offset + message.bytes.size ≤ extent := by omega
  have fits : message.bytes.size < 2^64 := by omega
  have codeValid : (codeRegion base).Valid := by
    have bound := placement.imageValid
    change base.toNat + (0x700 + 8 * ROUNDS) ≤ 2^64 at bound
    change base.toNat + 0x700 ≤ 2^64
    omega
  have codeInImage {p : Val} (within : (codeRegion base).Contains p) : memory.image.Contains p := by
    obtain ⟨lo, hi⟩ := within
    exact ⟨lo, by change p.toNat < base.toNat + 0x700 at hi; change p.toNat < base.toNat + (0x700 + 8 * ROUNDS); omega⟩
  have pointer (off : Nat) (within : off < 0x700) :
      canonical (base + BitVec.ofNat 64 off) = true :=
    placement.canonicalAddresses _ (.inl (.inr (codeInImage
      (caller_region_contains_offset _ codeValid off within))))
  have outside {p : Val} (notFrame : ¬ memory.frame.Contains p) :
      488 ≤ (p - frameBase cpu).toNat :=
    Nat.le_trans (by decide : 488 ≤ 496) (caller_outside_delta _ placement.frameValid p notFrame)
  have call : CallEntry base cpu message := by
    refine ⟨atEntry, live, forward, input, fits, ?_, ?_, constants, ?_,
      pointer 189 (by decide), pointer 191 (by decide), pointer 77 (by decide), pointer 245 (by decide)⟩
    · intro i
      apply outside
      intro inFrame
      have inside := caller_region_contains_offset _ placement.inputValid i.val
        (by change i.val < extent; have := i.isLt; omega)
      exact placement.inputDisjoint _ ⟨inside, inFrame⟩
    · intro i hi
      apply outside
      intro inFrame
      unfold payloadStart at inFrame
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at inFrame
      exact placement.inputDisjoint _ ⟨caller_region_contains_offset _ placement.inputValid (message.offset+i)
        (by change message.offset+i < extent; omega), inFrame⟩
    · intro i k
      apply outside
      intro inFrame
      have address : wordAddress (base + 0x700#64) i.val + BitVec.ofNat 64 k.val =
          base + BitVec.ofNat 64 (0x700 + 8 * i.val + k.val) := by
        simp only [wordAddress, BitVec.ofNat_add, BitVec.add_assoc]
      rw [address] at inFrame
      exact placement.frameImage _ ⟨inFrame, caller_region_contains_offset _ placement.imageValid _
        (by change 0x700 + 8*i.val + k.val < 0x700 + 8*ROUNDS; have := i.isLt; have := k.isLt; omega)⟩
  have apart (i : Nat) (within : i < 496) :
      32 ≤ (frameBase cpu + BitVec.ofNat 64 i - cpu.regs.get .rsi).toNat := by
    apply caller_outside_delta memory.digest placement.digestValid
    intro hit
    exact placement.digestDisjoint _ ⟨hit, caller_region_contains_offset _ placement.frameValid i within⟩
  have headerBase : memory.header.base.toNat = (cpu.regs.get .rdi).toNat + 8 := by
    change ((cpu.regs.get .rdi) + 8#64).toNat = _
    rw [BitVec.toNat_add, show (8#64 : Val).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  have payloadBase (nonempty : message.bytes.size > 0) :
      (memory.payload message).base.toNat = (cpu.regs.get .rdi).toNat + message.offset := by
    change ((cpu.regs.get .rdi) + BitVec.ofNat 64 message.offset).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : message.offset < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have readProtected {p : Val} (read : memory.reads message p) : memory.scope.protected p := by
    rcases read with inHeader | inPayload | inFrame | inImage
    · change memory.header.base.toNat ≤ p.toNat ∧ p.toNat < memory.header.base.toNat + 16 at inHeader
      rw [headerBase] at inHeader
      exact .inl (.inl ⟨by change (cpu.regs.get .rdi).toNat ≤ p.toNat; omega,
        by change p.toNat < (cpu.regs.get .rdi).toNat + extent; omega⟩)
    · change (memory.payload message).base.toNat ≤ p.toNat ∧
        p.toNat < (memory.payload message).base.toNat + message.bytes.size at inPayload
      rw [payloadBase (by omega)] at inPayload
      exact .inl (.inl ⟨by change (cpu.regs.get .rdi).toNat ≤ p.toNat; omega,
        by change p.toNat < (cpu.regs.get .rdi).toNat + extent; omega⟩)
    · exact .inr (.inr inFrame)
    · exact .inl (.inr inImage)
  have regions : RawKeccakRegions base cpu message extent := by
    refine ⟨?_, ?_, placement.frameValid, placement.digestValid, placement.imageValid, ?_, ?_⟩
    · change memory.header.base.toNat + 16 ≤ 2^64
      rw [headerBase]
      omega
    · change (memory.payload message).base.toNat + message.bytes.size ≤ 2^64
      by_cases zero : message.bytes.size = 0
      · rw [zero]
        have := (memory.payload message).base.isLt
        omega
      · rw [payloadBase (by omega)]
        omega
    · exact fun p read => placement.canonicalAddresses p (readProtected read)
    · exact fun p write => placement.canonicalAddresses p (.inr write)
  refine ⟨call, image, link, apart, ?_, raw_data_grants regions call apart round_decoded, ?_,
    placement.digestValid, placement.frameValid, ?_⟩
  · intro i hi
    have exactLength : byteLength instructions = 0x700 := by decide +kernel
    rw [exactLength] at hi
    have point := caller_region_contains_offset _ codeValid i hi
    have inImage := codeInImage point
    exact ⟨pointer i hi, point, fun overlap =>
      overlap.elim (fun hit => placement.digestImage _ ⟨hit, inImage⟩)
        (fun hit => placement.frameImage _ ⟨hit, inImage⟩)⟩
  · exact ⟨fun _ h => readProtected h, fun _ h => h, fun _ h => .inl (.inr (codeInImage h))⟩
  · intro aligned
    have mem : memory.Valid message (KeccakProofAuthority base cpu extent) := by
      refine ⟨placement.layout, placement.sizeFits, placement.extentFits, placement.inputValid, placement.digestValid,
        placement.frameValid, placement.imageValid, placement.inputAligned, aligned, placement.digestInput,
        placement.digestDisjoint, placement.digestImage, ?_, placement.frameImage, ?_, ?_, ?_, ?_, ?_⟩
      · intro p both
        exact placement.inputDisjoint p ⟨both.2, both.1⟩
      · exact fun _ h => .inl (.inl h)
      · exact fun _ h => .inr (.inr h)
      · exact fun _ h => .inl (.inr h)
      · exact fun _ h => .inr h
      · exact fun _ h => .inl h
    let entry : MemoryEntry base cpu message extent (KeccakProofAuthority base cpu extent) :=
      ⟨mem, fun _ h => h, placement.canonicalAddresses, image, constants, placement.stackAligned,
        placement.stackCapacity, input, atEntry, live, forward, link⟩
    refine ⟨entry, ?_⟩
    intro env
    have complete : Crypto.Keccak256.X86_64.specification.Complete :=
      Crypto.Keccak256.X86_64.keccak256.equal.referenceAndSafety
    obtain ⟨out, events, run, _, result, _⟩ := complete (NamedKeccakCaller base cpu message extent entry) env
    exact ⟨out, events, run.1, result⟩

end Discv5.Hash.X86_64
