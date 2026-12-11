import Proofs.HMACSHA256.X86Code
import Proofs.Discv5CopyX86_64

namespace Discv5.Hash.X86_64

open X86

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def archive : Array UInt8 :=
  #[0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x81,
    0xec, 0x58, 0x01, 0x00, 0x00, 0x48, 0x89, 0xd3, 0x48, 0x89, 0xcd, 0x48,
    0xc7, 0x04, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0xc7, 0x44, 0x24, 0x08,
    0x18, 0x00, 0x00, 0x00, 0x48, 0x89, 0x74, 0x24, 0x10, 0x48, 0x89, 0xf1,
    0x48, 0x89, 0xfe, 0x48, 0x8d, 0x7c, 0x24, 0x18, 0xf3, 0xa4, 0x48, 0x89,
    0xe7, 0x48, 0x89, 0xde, 0x48, 0x85, 0xed, 0x75, 0x07, 0xe8, 0x00, 0x00,
    0x00, 0x00, 0xeb, 0x05, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4,
    0x58, 0x01, 0x00, 0x00, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c,
    0x5d, 0x5b, 0xc3]

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 8, 10, 17, 20, 23, 31, 40, 45, 48, 51, 56, 58, 61, 64,
   67, 69, 74, 76, 81, 88, 90, 92, 94, 96, 97, 98]

def extent : Nat := 99

def decodePrefix (bytes : Array UInt8) (offset : Nat) : Option Instr :=
  if bytes[offset]? == some 0xf3 ∧ bytes[offset + 1]? == some 0xa4 then
    some Discv5.Copy.X86_64.copyBytes
  else if bytes[offset]? == some 0x48 ∧ bytes[offset + 1]? == some 0x85 ∧ bytes[offset + 2]? == some 0xed then
    some ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩
  else if bytes[offset]? == some 0x48 ∧ bytes[offset + 1]? == some 0x89 ∧ bytes[offset + 2]? == some 0xe7 then
    some ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩
  else if bytes[offset]? == some 0x48 ∧ bytes[offset + 1]? == some 0x89 ∧ bytes[offset + 2]? == some 0xde then
    some ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩
  else if bytes[offset]? == some 0x75 ∧ bytes[offset + 1]? == some 0x07 then
    some ⟨.jcc .ne 7, 2⟩
  else if bytes[offset]? == some 0xeb ∧ bytes[offset + 1]? == some 0x05 then
    some ⟨.jmp (.rel 5), 2⟩
  else Crypto.HMACSHA256.X86_64.decodeAt ⟨0, bytes⟩ offset

def decodeReturn (bytes : Array UInt8) (offset : Nat) : Option Instr :=
  if bytes[offset]? == some 0x48 ∧ bytes[offset + 1]? == some 0x81 ∧
      bytes[offset + 2]? == some 0xc4 ∧ bytes[offset + 3]? == some 0x58 ∧
      bytes[offset + 4]? == some 0x01 ∧ bytes[offset + 5]? == some 0x00 ∧
      bytes[offset + 6]? == some 0x00 then
    some ⟨.bin .add .q (.reg .rsp) (.imm 344), 7⟩
  else if bytes[offset]? == some 0x41 then
    match bytes[offset + 1]? with
    | some 0x5f => some ⟨.pop .q (.reg .r15), 2⟩
    | some 0x5e => some ⟨.pop .q (.reg .r14), 2⟩
    | some 0x5d => some ⟨.pop .q (.reg .r13), 2⟩
    | some 0x5c => some ⟨.pop .q (.reg .r12), 2⟩
    | _ => Crypto.HMACSHA256.X86_64.decodeAt ⟨0, bytes⟩ offset
  else if bytes[offset]? == some 0x5d then some ⟨.pop .q (.reg .rbp), 1⟩
  else if bytes[offset]? == some 0x5b then some ⟨.pop .q (.reg .rbx), 1⟩
  else if bytes[offset]? == some 0xc3 then some ⟨.ret, 1⟩
  else Crypto.HMACSHA256.X86_64.decodeAt ⟨0, bytes⟩ offset

def decode (bytes : Array UInt8) (offset : Nat) : Option Instr :=
  if 81 ≤ offset then decodeReturn bytes offset
  else if offset < 56 then decodePrefix (bytes.extract 0 56) offset else decodePrefix bytes offset

def bytes32 (value : UInt32) : Array UInt8 :=
  ((List.range 4).map fun i => UInt8.ofNat (value.toNat / 256 ^ i)).toArray

def image (sha keccak : UInt32) : Array UInt8 :=
  archive.extract 0 70 ++ (bytes32 sha ++ (archive.extract 74 77 ++ (bytes32 keccak ++ archive.extract 81 extent)))

theorem image_before_calls (sha keccak : UInt32) (i : Nat) (before : i < 70) :
    (image sha keccak)[i]? = archive[i]? := by
  have inside : i < (archive.extract 0 70).size := by
    simpa only [show (archive.extract 0 70).size = 70 from rfl] using before
  rw [image, Array.getElem?_append_left inside, Array.getElem?_extract]
  have limit : min 70 archive.size - 0 = 70 := rfl
  rw [limit, if_pos before, Nat.zero_add]

theorem image_extent (sha keccak : UInt32) : (image sha keccak).size = extent := by
  have byteSize (value : UInt32) : (bytes32 value).size = 4 := by simp [bytes32]
  simp only [image, Array.size_append, byteSize]
  rfl

set_option maxHeartbeats 200000 in
theorem image_prologue_slice (sha keccak : UInt32) :
    (image sha keccak).extract 0 56 = archive.extract 0 56 := by
  have linkedExtent : min 56 (image sha keccak).size - 0 = 56 := by rw [image_extent]; rfl
  have archiveExtent : min 56 archive.size - 0 = 56 := rfl
  apply Array.ext
  · simp only [Array.size_extract, linkedExtent, archiveExtent]
  · intro i h h'
    apply Option.some.inj
    rw [← Array.getElem?_eq_getElem h, ← Array.getElem?_eq_getElem h']
    rw [Array.getElem?_extract, Array.getElem?_extract]
    have inside : i < 56 := by simpa only [Array.size_extract, linkedExtent] using h
    rw [linkedExtent, archiveExtent, if_pos inside, if_pos inside, Nat.zero_add]
    exact image_before_calls sha keccak i (by omega)

theorem image_prologue (sha keccak : UInt32) (i : Nat) (inside : i < 56) :
    decode (image sha keccak) i = decode archive i := by
  have notReturn : ¬81 ≤ i := by omega
  simp only [decode, if_neg notReturn, if_pos inside, image_prologue_slice]

theorem image_repeat (sha keccak : UInt32) :
    decode (image sha keccak) 56 = some Discv5.Copy.X86_64.copyBytes := by
  unfold decode
  rw [if_neg (by decide : ¬81 ≤ 56), if_neg (by decide : ¬56 < 56)]
  unfold decodePrefix
  rw [image_before_calls sha keccak 56 (by decide), image_before_calls sha keccak 57 (by decide)]
  rfl

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then
    decode ((List.range extent).toArray.map fun i => UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 i))) offset
  else none

def readImage (base : Val) (memory : Mem) : Array UInt8 :=
  ((List.range extent).map fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i))).toArray

def imageLoaded (base : Val) (memory : Mem) (sha keccak : UInt32) : Prop :=
  readImage base memory = image sha keccak

theorem archive_extent : archive.size = extent := rfl
theorem archive_image : image 0 0 = archive := rfl

set_option cbv.warning false in
theorem archive_offsets :
    offsets.map (fun offset => ((decode archive offset).map Instr.len).getD 0) =
      [1,1,2,2,2,2,7,3,3,8,9,5,3,3,5,2,3,3,3,2,5,2,5,7,2,2,2,2,1,1,1] := by cbv

structure CallRelocation (base sha keccak : Val) (shaWord keccakWord : UInt32) : Prop where
  shaCall : decode (image shaWord keccakWord) 69 = some ⟨.call (.rel (sha - (base + 74))), 5⟩
  keccakCall : decode (image shaWord keccakWord) 76 = some ⟨.call (.rel (keccak - (base + 81))), 5⟩

theorem fetched_at {base : Val} {s : Cpu} {sha keccak : UInt32} {offset : Nat}
    (site : offset ∈ offsets) (range : offset < extent) (pc : s.rip = base + BitVec.ofNat 64 offset)
    (loaded : imageLoaded base s.mem sha keccak) :
    fetch base s = decode (image sha keccak) offset := by
  have delta : (s.rip - base).toNat = offset := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    exact Nat.lt_trans range (by decide)
  unfold fetch
  rw [delta, if_pos site]
  have view (items : List Nat) :
      items.toArray.map (fun i => UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 i))) =
      (items.map fun i => UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 i))).toArray := by simp
  rw [view]
  exact congrArg (fun bytes => decode bytes offset) loaded

end Discv5.Hash.X86_64
