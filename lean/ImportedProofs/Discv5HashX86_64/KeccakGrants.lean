import ImportedProofs.Discv5HashX86_64.KeccakRaw

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline Crypto.Keccak256
open Crypto.Keccak256.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Cryptography.Hash.Keccak (ROUNDS)

-- These are the region bounds and canonical-address checks needed by the actual
-- x86 scalar loads and stores. They also cover unaligned output bytes.
structure RawKeccakRegions (base : Val) (s : Cpu) (message : Crypto.Reference.ByteList)
    (extent : Nat) : Prop where
  headerValid : (callMemory base s extent).header.Valid
  payloadValid : ((callMemory base s extent).payload message).Valid
  frameValid : (callMemory base s extent).frame.Valid
  digestValid : (callMemory base s extent).digest.Valid
  imageValid : (callMemory base s extent).image.Valid
  readableCanonical : ∀ p, (callMemory base s extent).reads message p → canonical p = true
  writableCanonical : ∀ p, (callMemory base s extent).scope.exclusive p → canonical p = true

private theorem raw_slice_grant {base : Val} {s : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    (entry : RawKeccakRegions base s message extent) (region : Region)
    (valid : region.Valid) (write : Bool) {off n : Nat} (within : off + n ≤ region.bytes)
    (permitted : ∀ p, region.Contains p → if write then (callMemory base s extent).scope.exclusive p
      else (callMemory base s extent).reads message p) :
    AllowedData (logicalAuthority base (callMemory base s extent) message)
      ⟨write, region.base + BitVec.ofNat 64 off, n⟩ := by
  rintro p ⟨j, inside, rfl⟩
  change j < n at inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have byte := caller_region_contains_offset region valid (off + j) (by omega)
  have access := permitted _ byte
  cases write
  · exact ⟨entry.readableCanonical _ access, access⟩
  · exact ⟨entry.writableCanonical _ access, access⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem raw_data_grants {base : Val} {s : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    (entry : RawKeccakRegions base s message extent) (call : CallEntry base s message)
    (apart : ∀ i < 496, 32 ≤ (frameBase s + BitVec.ofNat 64 i - s.regs.get .rsi).toNat)
    {code : List Instr} (identified : roundCode = some code) :
    DataGranted (logicalAuthority base (callMemory base s extent) message) (callCode code message.bytes) s := by
  let memory := callMemory base s extent
  let rights := logicalAuthority base memory message
  have header (off : Nat) (fits : off + 8 ≤ 16) :
      AllowedData rights ⟨false, memory.header.base + BitVec.ofNat 64 off, 8⟩ :=
    raw_slice_grant entry memory.header entry.headerValid false fits (fun _ h => .inl h)
  have payloadRead (off n : Nat) (fits : off + n ≤ message.bytes.size) :
      AllowedData rights ⟨false, (memory.payload message).base + BitVec.ofNat 64 off, n⟩ :=
    raw_slice_grant entry (memory.payload message) entry.payloadValid false fits (fun _ h => .inr (.inl h))
  have frameRead (off n : Nat) (fits : off + n ≤ 496) :
      AllowedData rights ⟨false, memory.frame.base + BitVec.ofNat 64 off, n⟩ :=
    raw_slice_grant entry memory.frame entry.frameValid false fits (fun _ h => .inr (.inr (.inl h)))
  have frameWrite (off n : Nat) (fits : off + n ≤ 496) :
      AllowedData rights ⟨true, memory.frame.base + BitVec.ofNat 64 off, n⟩ :=
    raw_slice_grant entry memory.frame entry.frameValid true fits (fun _ h => .inr h)
  have scratch (off : Nat) : frameBase s + 200#64 + BitVec.ofNat 64 off =
      memory.frame.base + BitVec.ofNat 64 (200 + off) := by
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have scratchRead : ReadBytes rights (frameBase s + 200#64) 136 := by
    intro i fit
    rw [scratch]
    exact frameRead (200 + i) 1 (by omega)
  have scratchWrite : WriteBytes rights (frameBase s + 200#64) 136 := by
    intro i fit
    rw [scratch]
    exact frameWrite (200 + i) 1 (by omega)
  have scratchWords : ReadWords rights (frameBase s + 200#64) 17 := by
    intro i fit
    unfold wordAddress
    rw [scratch]
    exact frameRead (200 + 8 * i) 8 (by omega)
  have scratchZero : WriteWords rights (frameBase s + 200#64) 17 := by
    intro i fit
    unfold wordAddress
    rw [scratch]
    exact frameWrite (200 + 8 * i) 8 (by omega)
  have constants : ReadWords rights (base + 0x700#64) ROUNDS := by
    intro i fit
    have address : wordAddress (base + 0x700#64) i = base + BitVec.ofNat 64 (0x700 + 8 * i) := by
      simp only [wordAddress, BitVec.ofNat_add, BitVec.add_assoc]
    rw [address]
    exact raw_slice_grant entry memory.image entry.imageValid false
      (by change 0x700 + 8 * i + 8 ≤ 0x700 + 8 * ROUNDS; omega) (fun _ h => .inr (.inr (.inr h)))
  have digest : WriteWords rights (s.regs.get .rsi) 4 := by
    intro i fit
    exact raw_slice_grant entry memory.digest entry.digestValid true
      (by change 8 * i + 8 ≤ 32; omega) (fun _ h => .inl h)
  have offset : AllowedData rights ⟨false, s.regs.get .rdi + 8#64, 8⟩ := by
    have h := header 0 (by decide)
    change AllowedData rights ⟨false, s.regs.get .rdi + 8#64 + 0#64, 8⟩ at h
    rwa [BitVec.add_zero] at h
  have count : AllowedData rights ⟨false, s.regs.get .rdi + 16#64, 8⟩ := by
    have h := header 8 (by decide)
    change AllowedData rights ⟨false, s.regs.get .rdi + 8#64 + 8#64, 8⟩ at h
    rw [BitVec.add_assoc] at h
    exact h
  exact call_granted identified rights s message call offset count
    (fun i fit => payloadRead (8*i) 8 (by omega)) (fun i fit => payloadRead i 1 (by omega))
    (fun i fit => frameRead (8*i) 8 (by omega)) (fun i fit => frameWrite (8*i) 8 (by omega))
    scratchRead scratchWrite scratchWords scratchZero constants digest apart

end Discv5.Hash.X86_64
