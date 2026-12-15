import Proofs.Discv5ShellReceiveMacOSX86Decode
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ShellReceive.MacOS.X86_64
open X86 Discv5.Baseline

abbrev Slot := Fin 197

def encoded (i : Slot) : List UInt8 := linkedSites[i.val]!.1
def instruction (i : Slot) : Instr := linkedSites[i.val]!.2
def offset (i : Slot) : Nat := linkedInstructionOffsets[i.val]!
def pcAt (base : Val) (i : Slot) : Val := base + BitVec.ofNat 64 (offset i)

def text (base : Val) : Region := ⟨base, linkedBody.length⟩

def loaded (memory : Mem) (base : Val) (image : List UInt8) : Prop :=
  ∀ i < image.length, memory.read (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

def fetch (state : Cpu) (length : Nat) : List UInt8 :=
  (List.range length).map fun i => UInt8.ofBitVec (state.mem.read (state.rip + BitVec.ofNat 64 i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem slot_geometry : ∀ i : Slot,
    encoded i = ((linkedBody.drop (offset i)).take (instruction i).len) ∧
      offset i + (instruction i).len ≤ linkedBody.length ∧
      0 < (instruction i).len := by
  decide +kernel

theorem slot_instruction (i : Slot) : decodeReceive (encoded i) = some (instruction i) := by
  apply linked_decode_at
  have present : i.val < linkedSites.length := by rw [byte_geometry.2.1]; exact i.isLt
  have pair : (encoded i, instruction i) = linkedSites[i.val] := by
    unfold encoded instruction
    rw [getElem!_pos linkedSites _ present]
  exact pair.symm ▸ List.getElem_mem present

theorem fetched_bytes {base : Val} {s : Cpu}
    (loadedImage : loaded s.mem base linkedBody) (slot : Slot) (pc : s.rip = pcAt base slot) :
    fetch s (instruction slot).len = encoded slot := by
  obtain ⟨layout, fit, _⟩ := slot_geometry slot
  rw [layout]
  unfold fetch
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  · intro j left right
    have imageByte : offset slot + j < linkedBody.length := by
      simp only [List.length_map, List.length_range] at left
      omega
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [pc, pcAt, BitVec.add_assoc, ← BitVec.ofNat_add, loadedImage _ imageByte]
    rw [getElem!_pos linkedBody _ imageByte]

theorem fetched_instruction {base : Val} {s : Cpu}
    (loadedImage : loaded s.mem base linkedBody) (slot : Slot) (pc : s.rip = pcAt base slot) :
    decodeReceive (fetch s (instruction slot).len) = some (instruction slot) :=
  (congrArg decodeReceive (fetched_bytes loadedImage slot pc)).trans (slot_instruction slot)

theorem loaded_stable {base : Val} {before after : Mem}
    (valid : (text base).Valid) (initial : loaded before base linkedBody)
    (outsideWrites : ∀ a, (text base).Contains a → after.read a = before.read a) :
    loaded after base linkedBody := by
  intro i within
  exact (outsideWrites (base + BitVec.ofNat 64 i) (Discv5.Bucket.X86_64.offset_in valid within)).trans
    (initial i within)

end Discv5.ShellReceive.MacOS.X86_64
