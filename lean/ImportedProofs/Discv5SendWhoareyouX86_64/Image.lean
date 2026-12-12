import ImportedProofs.Discv5ReseedX86_64.Image

namespace Discv5.SendWhoareyou.X86_64

open X86

def archiveTemplate : Array UInt8 := #[
  0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xec, 0x08, 0x49, 0x89,
  0xff, 0x48, 0x89, 0xf3, 0x49, 0x8d, 0xaf, 0x08, 0x2b, 0x00, 0x00, 0x4c, 0x8d, 0x65, 0x50, 0x48,
  0xc7, 0x45, 0x10, 0x2f, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x45, 0x00, 0x48, 0x00, 0x00, 0x00, 0x48,
  0xc7, 0x45, 0x08, 0x18, 0x00, 0x00, 0x00, 0x49, 0xc7, 0x44, 0x24, 0x10, 0x00, 0x00, 0x00, 0x00,
  0x49, 0xc7, 0x04, 0x24, 0x48, 0x00, 0x00, 0x00, 0x49, 0xc7, 0x44, 0x24, 0x08, 0x18, 0x00, 0x00,
  0x00, 0x48, 0x8d, 0x7d, 0x18, 0x48, 0x8d, 0x73, 0x58, 0xba, 0x2f, 0x00, 0x00, 0x00, 0xe8, 0x00,
  0x00, 0x00, 0x00, 0x48, 0x89, 0xdf, 0x48, 0x8d, 0x73, 0x48, 0x48, 0x89, 0xea, 0x4c, 0x89, 0xe1,
  0xe8, 0x00, 0x00, 0x00, 0x00, 0x4d, 0x8d, 0xaf, 0x78, 0x1a, 0x00, 0x00, 0x49, 0xc7, 0x45, 0x10,
  0x3f, 0x00, 0x00, 0x00, 0x49, 0xc7, 0x45, 0x00, 0x18, 0x05, 0x00, 0x00, 0x49, 0xc7, 0x45, 0x08,
  0x18, 0x00, 0x00, 0x00, 0x49, 0x8d, 0x7d, 0x18, 0x48, 0x8d, 0x73, 0x48, 0xba, 0x10, 0x00, 0x00,
  0x00, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xc7, 0x49, 0x8d, 0x74, 0x24, 0x18, 0xba, 0x2f,
  0x00, 0x00, 0x00, 0xe8, 0x00, 0x00, 0x00, 0x00, 0x4c, 0x89, 0xff, 0x48, 0x8d, 0x73, 0x20, 0xe8,
  0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xc4, 0x08, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c,
  0x5d, 0x5b, 0xc3]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 27, 31, 39, 47, 55, 64, 72, 81, 85, 89, 94, 99, 102, 106, 109, 112, 117, 124, 132, 140, 148, 152, 156, 161, 166, 169, 174, 179, 184, 187, 191, 196, 200, 202, 204, 206, 208, 209, 210]
def lengths : List Nat := [1, 1, 2, 2, 2, 2, 4, 3, 3, 7, 4, 8, 8, 8, 9, 8, 9, 4, 4, 5, 5, 3, 4, 3, 3, 5, 7, 8, 8, 8, 4, 4, 5, 5, 3, 5, 5, 5, 3, 4, 5, 4, 2, 2, 2, 2, 1, 1, 1]
def calls : List Nat := [94, 112, 161, 179, 191]
def extent : Nat := 211

structure CallWords where
  copyHeader : UInt32
  maskHeader : UInt32
  copyIV : UInt32
  copyMasked : UInt32
  send : UInt32

private def setCall (bytes : Array UInt8) (site : Nat) (word : UInt32) : Array UInt8 :=
  (List.range 4).foldl (fun data i => data.set! (site + 1 + i) (UInt8.ofNat (word.toNat / 256 ^ i))) bytes

def image (edges : CallWords) : Array UInt8 :=
  setCall (setCall (setCall (setCall (setCall archiveTemplate 94 edges.copyHeader)
    112 edges.maskHeader) 161 edges.copyIV) 179 edges.copyMasked) 191 edges.send

private theorem setCall_other (bytes : Array UInt8) (site index : Nat) (word : UInt32)
    (outside : ¬(site < index ∧ index ≤ site + 4)) (bound : index < bytes.size) :
    (setCall bytes site word)[index]! = bytes[index]! := by
  have same (values : Array UInt8) (offset : Nat) (fit : offset < 4)
      (valid : index < values.size) (byte : UInt8) :
      (values.set! (site + 1 + offset) byte)[index]! = values[index]! := by
    simp only [Array.set!_eq_setIfInBounds]
    have inside : index < (values.setIfInBounds (site + 1 + offset) byte).size := by
      simpa using valid
    rw [getElem!_pos (values.setIfInBounds (site + 1 + offset) byte) index inside,
      getElem!_pos values index valid]
    exact Array.getElem_setIfInBounds_ne _ (by omega)
  have fold (indices : List Nat) (allowed : ∀ j ∈ indices, j < 4)
      (values : Array UInt8) (valid : index < values.size) :
      (indices.foldl (fun data j => data.set! (site + 1 + j)
        (UInt8.ofNat (word.toNat / 256 ^ j))) values)[index]! = values[index]! := by
    induction indices generalizing values with
    | nil => rfl
    | cons j tail ih =>
      simp only [List.foldl_cons]
      rw [ih (fun k member => allowed k (.tail _ member)) _ (by simpa using valid)]
      exact same values j (allowed j (.head _)) valid _
  exact fold (List.range 4) (fun j => List.mem_range.mp) bytes bound

private theorem setCall_size (bytes : Array UInt8) (site : Nat) (word : UInt32) :
    (setCall bytes site word).size = bytes.size := by
  have fold (indices : List Nat) (values : Array UInt8) :
      (indices.foldl (fun data j => data.set! (site + 1 + j)
        (UInt8.ofNat (word.toNat / 256 ^ j))) values).size = values.size := by
    induction indices generalizing values with
    | nil => rfl
    | cons j tail ih =>
      rw [List.foldl_cons, ih, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  exact fold (List.range 4) bytes

theorem image_unchanged (edges : CallWords) (index : Nat)
    (outside : ∀ site ∈ calls, ¬(site < index ∧ index ≤ site + 4))
    (bound : index < extent) : (image edges)[index]! = archiveTemplate[index]! := by
  unfold image
  repeat rw [setCall_other _ _ index _ (outside _ (by decide +kernel))
    (by simpa only [setCall_size] using bound)]

abbrev decode := Discv5.Reseed.X86_64.decode

def decodedBytes (edges : CallWords) (offset : Nat) : Array UInt8 :=
  if offset ∈ calls then image edges else archiveTemplate

def fetch (base : Val) (edges : CallWords) (s : Cpu) : Option Instr := do
  let offset := (s.rip - base).toNat
  let bytes := decodedBytes edges offset
  guard (offset ∈ offsets)
  let instruction ← decode bytes offset
  guard (offset + instruction.len ≤ extent)
  guard ((List.range instruction.len).all fun i =>
    s.mem.read (s.rip + BitVec.ofNat 64 i) == bytes[offset + i]!.toBitVec)
  pure instruction

structure Relocations (base copy ctr send : Val) (edges : CallWords) : Prop where
  copyHeader : decode (image edges) 94 = some ⟨.call (.rel (copy - (base + 99))), 5⟩
  maskHeader : decode (image edges) 112 = some ⟨.call (.rel (ctr - (base + 117))), 5⟩
  copyIV : decode (image edges) 161 = some ⟨.call (.rel (copy - (base + 166))), 5⟩
  copyMasked : decode (image edges) 179 = some ⟨.call (.rel (copy - (base + 184))), 5⟩
  send : decode (image edges) 191 = some ⟨.call (.rel (send - (base + 196))), 5⟩

theorem exact_extent : archiveTemplate.size = extent := rfl

set_option maxRecDepth 8192 in
theorem image_decodes : offsets.map (fun off => ((decode archiveTemplate off).map Instr.len).getD 0) = lengths := by
  decide +kernel

theorem only_direct_calls :
    offsets.filter (fun i => archiveTemplate[i]? == some 0xe8) = calls := by decide +kernel

end Discv5.SendWhoareyou.X86_64
