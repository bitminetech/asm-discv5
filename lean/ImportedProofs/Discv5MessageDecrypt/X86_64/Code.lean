import Proofs.AES128GCMAD.X86Equal

namespace Discv5.MessageDecrypt.X86_64

open X86

def archive : Array UInt8 :=
  #[0x53,
   0x55,
   0x41, 0x54,
   0x41, 0x55,
   0x41, 0x56,
   0x41, 0x57,
   0x48, 0x81, 0xec, 0x28, 0x05, 0x00, 0x00,
   0x48, 0x89, 0xfb,
   0x48, 0x89, 0xf5,
   0x49, 0x89, 0xd4,
   0x49, 0x89, 0xcd,
   0x4c, 0x8b, 0xb3, 0x20, 0x02, 0x00, 0x00,
   0x4d, 0x8b, 0x7c, 0x24, 0x10,
   0x4d, 0x29, 0xf7,
   0x72, 0x5c,
   0x49, 0x83, 0xff, 0x11,
   0x72, 0x56,
   0x49, 0x81, 0xff, 0x18, 0x05, 0x00, 0x00,
   0x77, 0x4d,
   0x4c, 0x89, 0x7c, 0x24, 0x10,
   0x48, 0xc7, 0x04, 0x24, 0x18, 0x05, 0x00, 0x00,
   0x48, 0xc7, 0x44, 0x24, 0x08, 0x18, 0x00, 0x00, 0x00,
   0x49, 0x8b, 0x74, 0x24, 0x08,
   0x4c, 0x01, 0xe6,
   0x4c, 0x01, 0xf6,
   0x48, 0x8d, 0x7c, 0x24, 0x18,
   0x4c, 0x89, 0xfa,
   0xe8, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x89, 0xef,
   0x48, 0x8d, 0x73, 0x10,
   0x48, 0x89, 0xe2,
   0x48, 0x8d, 0x8b, 0x10, 0x02, 0x00, 0x00,
   0x4d, 0x89, 0xe8,
   0xe8, 0x00, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xf8, 0x03,
   0x75, 0x05,
   0xb8, 0x07, 0x00, 0x00, 0x00,
   0x48, 0x81, 0xc4, 0x28, 0x05, 0x00, 0x00,
   0x41, 0x5f,
   0x41, 0x5e,
   0x41, 0x5d,
   0x41, 0x5c,
   0x5d,
   0x5b,
   0xc3]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 17, 20, 23, 26, 29, 36, 41, 44, 46, 50, 52, 59, 61, 66, 74, 83, 88, 91, 94, 99, 102, 107, 110, 114, 117, 124, 127, 132, 136, 138, 143, 150, 152, 154, 156, 158, 159, 160]

def extent : Nat := 161

def callWrites (delta : UInt32) : List UInt8 :=
  (List.range 4).map fun i => UInt8.ofNat (delta.toNat / 256 ^ i)

def image (copy gcm : UInt32) : Array UInt8 :=
  (archive.toList.take 103 ++ callWrites copy ++
    (archive.toList.drop 107).take 21 ++ callWrites gcm ++ archive.toList.drop 132).toArray

def decode (bytes : Array UInt8) (offset : Nat) : Option Instr :=
  if bytes[offset]? == some 0xe8 then do
    let a ← bytes[offset + 1]?
    let b ← bytes[offset + 2]?
    let c ← bytes[offset + 3]?
    let d ← bytes[offset + 4]?
    return ⟨.call (.rel ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)), 5⟩
  else
    match bytes[offset]?, bytes[offset + 1]?, bytes[offset + 2]? with
    | some 0x4d, some 0x29, some 0xf7 => some ⟨.bin .sub .q (.reg .r15) (.reg .r14), 3⟩
    | some 0x77, some delta, _ => some ⟨.jcc .a (delta.toBitVec.signExtend 64), 2⟩
    | _, _, _ => Crypto.X86_64.decodeAt bytes offset

def imageLoaded (base : Val) (mem : Mem) (copy gcm : UInt32) : Prop :=
  ∀ j, j < extent → mem.read (base + BitVec.ofNat 64 j) = (image copy gcm)[j]!.toBitVec

def fetch (base : Val) (copy gcm : UInt32) (s : Cpu) : Option Instr := do
  let offset := (s.rip - base).toNat
  guard (offset ∈ offsets)
  let instruction ← decode (image copy gcm) offset
  guard (offset + instruction.len ≤ extent)
  guard ((List.range instruction.len).all fun j =>
    s.mem.read (s.rip + BitVec.ofNat 64 j) == (image copy gcm)[offset + j]!.toBitVec)
  return instruction

theorem fetched_at {base : Val} {copy gcm : UInt32} {s : Cpu} {i : Instr} {j : Nat}
    (one : j ∈ offsets) (bound : j + i.len ≤ extent)
    (atPC : s.rip = base + BitVec.ofNat 64 j)
    (loaded : imageLoaded base s.mem copy gcm)
    (decoded : decode (image copy gcm) j = some i) :
    fetch base copy gcm s = some i := by
  have jBound : j < 2 ^ 64 := by
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at one
    omega
  have exclusiveOffset : (s.rip - base).toNat = j := by
    rw [atPC, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt jBound]
  have bytesAt : ∀ k < i.len,
      s.mem.read (s.rip + BitVec.ofNat 64 k) = (image copy gcm)[j + k]!.toBitVec := by
    intro k inside
    have inCode : j + k < extent := by omega
    simp only [atPC, BitVec.add_assoc]
    rw [← BitVec.ofNat_add]
    exact loaded _ inCode
  simp [fetch, exclusiveOffset, one, decoded, bound]
  unfold guard
  rw [if_pos bytesAt]
  rfl

theorem archive_size : archive.size = extent := rfl

theorem unrelocated_image : image 0 0 = archive := rfl

def lengths : List Nat := [1, 1, 2, 2, 2, 2, 7, 3, 3, 3, 3, 7, 5, 3, 2, 4, 2, 7, 2, 5, 8, 9, 5, 3, 3, 5, 3, 5, 3, 4, 3, 7, 3, 5, 4, 2, 5, 7, 2, 2, 2, 2, 1, 1, 1]

def archiveChunks : List (Array UInt8) :=
  (offsets.zip lengths).map fun (off, size) => ((archive.toList.drop off).take size).toArray

def callChunk (delta : UInt32) : Array UInt8 := (0xe8 :: callWrites delta).toArray

def beforeCopy : List (Array UInt8) := archiveChunks.take 27
def betweenCalls : List (Array UInt8) := (archiveChunks.drop 28).take 5
def afterOpen : List (Array UInt8) := archiveChunks.drop 34

def chunks (copy gcm : UInt32) : List (Array UInt8) :=
  beforeCopy ++ [callChunk copy] ++ betweenCalls ++ [callChunk gcm] ++ afterOpen

theorem callWrites_length (delta : UInt32) : (callWrites delta).length = 4 := rfl

set_option maxRecDepth 4096 in
theorem chunks_flat (copy gcm : UInt32) : (chunks copy gcm).flatMap Array.toList = (image copy gcm).toList := by
  unfold chunks image
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, callChunk, List.append_assoc]
  rfl

theorem chunks_length (copy gcm : UInt32) : Crypto.Keccak256.byteLength (chunks copy gcm) = extent := by
  unfold Crypto.Keccak256.byteLength
  rw [chunks_flat]
  have length : archive.size = 161 := rfl
  simp [image, callWrites_length, extent, length]

theorem decode_callChunk (delta : UInt32) :
    decode (callChunk delta) 0 =
    some ⟨.call (.rel (((UInt8.ofNat (delta.toNat / 256 ^ 3)).toBitVec ++
      (UInt8.ofNat (delta.toNat / 256 ^ 2)).toBitVec ++
      (UInt8.ofNat (delta.toNat / 256)).toBitVec ++
      (UInt8.ofNat delta.toNat).toBitVec).signExtend 64)), 5⟩ := by
  have op : (callChunk delta)[0]? = some 0xe8 := rfl
  have a0 : (callChunk delta)[0 + 1]? = some (UInt8.ofNat (delta.toNat / 1)) := rfl
  have a := Nat.div_one delta.toNat ▸ a0
  have b : (callChunk delta)[0 + 2]? = some (UInt8.ofNat (delta.toNat / 256)) := rfl
  have c : (callChunk delta)[0 + 3]? = some (UInt8.ofNat (delta.toNat / 256 ^ 2)) := rfl
  have d : (callChunk delta)[0 + 4]? = some (UInt8.ofNat (delta.toNat / 256 ^ 3)) := rfl
  unfold decode
  rw [if_pos (show ((callChunk delta)[0]? == some 0xe8) = true by rw [op]; rfl), a, b, c, d]
  rfl

private abbrev parse := Crypto.Keccak256.decodeSequence (fun bytes => decode bytes 0) Instr.len

private theorem parse_join {headBytes tailBytes : List (Array UInt8)} {start mid stop : Nat}
    {left right : List (Nat × Instr)} (one : parse mid start headBytes = some left)
    (two : parse stop mid tailBytes = some right) :
    parse stop start (headBytes ++ tailBytes) = some (left ++ right) := by
  induction headBytes generalizing start left with
  | nil =>
    simp only [Crypto.Keccak256.decodeSequence] at one
    split at one
    · rename_i eq
      subst mid
      obtain rfl := Option.some.inj one
      exact two
    · contradiction
  | cons chunk rest ih =>
    simp only [Crypto.Keccak256.decodeSequence, List.cons_append] at one ⊢
    cases dc : decode chunk 0 with
    | none => simp [dc] at one
    | some inst =>
      try rw [dc] at one
      change (guard (f := Option) (0 < inst.len ∧ inst.len = chunk.size)).bind
        (fun _ => (parse mid (start + inst.len) rest).bind (fun tail => some ((start, inst) :: tail))) = some left at one
      change (guard (f := Option) (0 < inst.len ∧ inst.len = chunk.size)).bind
        (fun _ => (parse stop (start + inst.len) (rest ++ tailBytes)).bind (fun tail => some ((start, inst) :: tail))) = _

      by_cases width : 0 < inst.len ∧ inst.len = chunk.size
      · have ok : (guard (f := Option) (0 < inst.len ∧ inst.len = chunk.size)) = some () := by
          unfold guard
          rw [if_pos width]
          rfl
        simp only [ok, Option.bind_some] at one ⊢
        cases tail : parse mid (start + inst.len) rest with
        | none => rw [tail] at one; contradiction
        | some tailCode =>
          rw [tail] at one
          obtain rfl := Option.some.inj one
          rw [ih tail]
          rfl
      · have bad : (guard (f := Option) (0 < inst.len ∧ inst.len = chunk.size)) = none := by
          unfold guard
          rw [if_neg width]
          rfl
        simp only [bad, Option.bind_none] at one
        contradiction

def callDisplacement (delta : UInt32) : Val :=
  (((UInt8.ofNat (delta.toNat / 256 ^ 3)).toBitVec ++
    (UInt8.ofNat (delta.toNat / 256 ^ 2)).toBitVec ++
    (UInt8.ofNat (delta.toNat / 256)).toBitVec ++
    (UInt8.ofNat delta.toNat).toBitVec).signExtend 64)

def callInstruction (delta : UInt32) : Instr := ⟨.call (.rel (callDisplacement delta)), 5⟩

private theorem parse_call (start : Nat) (word : UInt32) :
    parse (start + 5) start [callChunk word] = some [(start, callInstruction word)] := by
  have dc : decode (callChunk word) 0 = some (callInstruction word) := decode_callChunk word
  have sz : (callChunk word).size = 5 := rfl
  simp [Crypto.Keccak256.decodeSequence, dc, guard, sz, callInstruction]


def staticSites (bytes : List (Array UInt8)) (start stop : Nat) : List (Nat × Instr) :=
  (parse stop start bytes).getD []

def linkedSites (copy gcm : UInt32) : List (Nat × Instr) :=
  staticSites beforeCopy 0 102 ++ [(102, callInstruction copy)] ++
    staticSites betweenCalls 107 127 ++ [(127, callInstruction gcm)] ++
    staticSites afterOpen 132 161

set_option maxRecDepth 4096 in
set_option cbv.warning false in
theorem parse_linked (copy gcm : UInt32) :
    parse extent 0 (chunks copy gcm) = some (linkedSites copy gcm) := by
  have first : parse 102 0 beforeCopy = some (staticSites beforeCopy 0 102) := by cbv
  have middle : parse 127 107 betweenCalls = some (staticSites betweenCalls 107 127) := by cbv
  have last : parse 161 132 afterOpen = some (staticSites afterOpen 132 161) := by cbv
  exact parse_join (parse_join (parse_join (parse_join first (parse_call 102 copy)) middle)
    (parse_call 127 gcm)) last

open private Crypto.X86_64.FieldReplay.decoded from Proofs.X86_64.FieldReplay in
theorem wrapper_decoded (copy gcm : UInt32) (off : Nat) :
    Crypto.X86_64.FieldReplay.decodeAt (fun chunk => decode chunk 0) (chunks copy gcm) off =
      Crypto.Keccak256.instructionAt (some (linkedSites copy gcm)) off := by
  unfold Crypto.X86_64.FieldReplay.decodeAt Crypto.X86_64.FieldReplay.decoded
  rw [chunks_length]
  exact congrArg (fun code => Crypto.Keccak256.instructionAt code off) (parse_linked copy gcm)

set_option maxRecDepth 4096 in
set_option cbv.warning false in
theorem linked_offsets (copy gcm : UInt32) : (linkedSites copy gcm).map Prod.fst = offsets := by
  simp only [linkedSites, List.map_append, List.map_cons, List.map_nil]
  cbv

private theorem linked_find {site : Nat} {i : Instr} {sites : List (Nat × Instr)}
    (found : (site, i) ∈ sites) (unique : (sites.map Prod.fst).Nodup) :
    sites.find? (fun entry => entry.1 == site) = some (site, i) := by
  induction sites with
  | nil => simp at found
  | cons first rest ih =>
    have ⟨outside, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp found with h | present
    · subst first
      simp
    · have other : first.1 ≠ site := by
        intro eq
        exact outside (List.mem_map.mpr ⟨(site, i), present, eq.symm⟩)
      simp [other, ih present tail]

theorem linked_decode_at {copy gcm : UInt32} {site : Nat} {i : Instr}
    (found : (site, i) ∈ linkedSites copy gcm) :
    Crypto.X86_64.FieldReplay.decodeAt (fun chunk => decode chunk 0) (chunks copy gcm) site = some i := by
  rw [wrapper_decoded]
  have uniq : ((linkedSites copy gcm).map Prod.fst).Nodup := by
    rw [linked_offsets]
    decide +kernel
  unfold Crypto.Keccak256.instructionAt
  change ((linkedSites copy gcm).find? (fun entry => entry.1 == site)).bind (fun entry => some entry.2) = some i
  rw [linked_find found uniq]
  rfl

theorem wrapper_loaded {base : Val} {s : Cpu} {copy gcm : UInt32}
    (h : imageLoaded base s.mem copy gcm) :
    Crypto.X86_64.FieldReplay.loaded (chunks copy gcm) base s := by
  intro j inside
  rw [chunks_length] at inside
  have size : (image copy gcm).size = extent := by
    change ((image copy gcm).toList).length = extent
    rw [← chunks_flat, ← Crypto.Keccak256.byteLength, chunks_length]
  have fits : j < (image copy gcm).size := size ▸ inside
  change UInt8.ofBitVec (s.mem.read (base + BitVec.ofNat 64 j)) = _
  rw [h j inside]
  rw [chunks_flat]
  rw [getElem!_pos ((image copy gcm).toList) j (by simpa using fits),
    getElem!_pos (image copy gcm) j fits]
  rfl

set_option cbv.warning false in
theorem archive_instruction_lengths :
    offsets.map (fun offset => ((decode archive offset).map Instr.len).getD 0) = lengths := by cbv

structure CallRelocation (base copy gcm : Val) (copyWord gcmWord : UInt32) : Prop where
  copyTarget : decode (image copyWord gcmWord) 102 = some ⟨.call (.rel (copy - (base + 107))), 5⟩
  gcmTarget : decode (image copyWord gcmWord) 127 = some ⟨.call (.rel (gcm - (base + 132))), 5⟩

set_option maxRecDepth 12000 in
theorem decode_linked_calls (copy gcm : UInt32) :
    decode (image copy gcm) 102 = some (callInstruction copy) ∧
    decode (image copy gcm) 127 = some (callInstruction gcm) := by
  have convert (offset : Nat) (word : UInt32)
      (matchBytes : ∀ j : Fin 5, (image copy gcm)[offset + j.val]? = (callChunk word)[j.val]?) :
      decode (image copy gcm) offset = some (callInstruction word) := by
    have h0 := matchBytes ⟨0, by decide⟩
    have h1 := matchBytes ⟨1, by decide⟩
    have h2 := matchBytes ⟨2, by decide⟩
    have h3 := matchBytes ⟨3, by decide⟩
    have h4 := matchBytes ⟨4, by decide⟩
    rw [Nat.add_zero] at h0
    have opcode : (callChunk word)[0]? = some 0xe8 := rfl
    have dc : decode (callChunk word) 0 = some (callInstruction word) := decode_callChunk word
    unfold decode at dc ⊢
    rw [h0, h1, h2, h3, h4]
    rw [if_pos (show ((callChunk word)[0]? == some 0xe8) = true by rw [opcode]; rfl)]
    rw [if_pos (show ((callChunk word)[0]? == some 0xe8) = true by rw [opcode]; rfl)] at dc
    exact dc
  constructor
  · refine convert 102 copy ?_
    intro i
    fin_cases i <;> rfl
  · refine convert 127 gcm ?_
    intro i
    fin_cases i <;> rfl

theorem linked_copy_site (copy gcm : UInt32) :
    (102, callInstruction copy) ∈ linkedSites copy gcm := by
  unfold linkedSites
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem linked_open_site (copy gcm : UInt32) :
    (127, callInstruction gcm) ∈ linkedSites copy gcm := by
  unfold linkedSites
  apply List.mem_append_left
  exact List.mem_append_right _ (List.mem_singleton_self _)

end Discv5.MessageDecrypt.X86_64
