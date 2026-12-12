import ImportedProofs.Discv5PacketDecode.X86_64.Image
import Proofs.Baseline

namespace Discv5.PacketDecode.X86_64

open X86

set_option maxRecDepth 16000

def ImageLoaded (base : Val) (edges : CallWords) (memory : Mem) : Prop :=
  ∀ i < extent, memory.read (base + BitVec.ofNat 64 i) = (image edges)[i]!.toBitVec

private def fixedInstructionBytes (off : Nat) (op : Instr) : Bool :=
  (List.range op.len).all fun j =>
    calls.all fun site => !decide (site < off + j ∧ off + j ≤ site + 4)

private theorem static_bytes :
    offsets.all (fun off => if off ∈ calls then true
      else (decode archiveTemplate off).any (fixedInstructionBytes off)) = true := by
  decide +kernel

theorem instruction_byte {edges : CallWords} {offset : Nat} {i : Instr} {j : Nat}
    (present : offset ∈ offsets) (decoded : decode (decodedBytes edges offset) offset = some i)
    (fit : offset + i.len ≤ extent) (inside : j < i.len) :
    (image edges)[offset + j]! = (decodedBytes edges offset)[offset + j]! := by
  by_cases branch : offset ∈ calls
  · simp only [decodedBytes, if_pos branch]
  · simp only [decodedBytes, if_neg branch] at decoded ⊢
    have checked := List.all_eq_true.mp static_bytes offset present
    simp only [if_neg branch, decoded, Option.any_some] at checked
    have fixed := List.all_eq_true.mp checked j (List.mem_range.mpr inside)
    exact image_unchanged edges _ (by omega) (fun site selected => by
      have h := List.all_eq_true.mp fixed site selected
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not] using h)

theorem fetch_loaded {base : Val} {edges : CallWords} {s : Cpu} {offset : Nat} {i : Instr}
    (pc : s.rip = base + BitVec.ofNat 64 offset) (present : offset ∈ offsets)
    (decoded : decode (decodedBytes edges offset) offset = some i)
    (fit : offset + i.len ≤ extent) (loaded : ImageLoaded base edges s.mem) :
    fetch base edges s = some i := by
  have offsetBound : offset < 2 ^ 64 := by
    unfold extent at fit
    omega
  have delta : (s.rip - base).toNat = offset := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetBound]
  have witness : (List.range i.len).all (fun j =>
      s.mem.read (s.rip + BitVec.ofNat 64 j) ==
        (decodedBytes edges offset)[offset + j]!.toBitVec) = true := by
    rw [List.all_eq_true]
    intro j hj
    have inside := List.mem_range.mp hj
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, loaded _ (by omega),
      instruction_byte present decoded fit inside, beq_self_eq_true]
  unfold fetch
  rw [delta]
  simp only [present, guard_true, decoded, pure]
  change (do
    guard (offset + i.len ≤ extent)
    guard (((List.range i.len).all fun j =>
      s.mem.read (s.rip + BitVec.ofNat 64 j) == (decodedBytes edges offset)[offset + j]!.toBitVec) = true)
    some i) = some i
  simp only [fit, witness, guard_true, pure]
  rfl

theorem fetch_agrees {base : Val} {edges : CallWords} {scope : Crypto.Baseline.BorrowScope}
    {s : Cpu} {m : Mem} (code : ∀ j < extent, scope.protected (base + BitVec.ofNat 64 j))
    (same : Crypto.Baseline.KeepsBorrowed scope s.mem.read m.read) :
    fetch base edges {s with mem := m} = fetch base edges s := by
  let offset := (s.rip - base).toNat
  let bytes := decodedBytes edges offset
  change (do
    guard (offset ∈ offsets)
    let i ← decode bytes offset
    guard (offset + i.len ≤ extent)
    guard ((List.range i.len).all fun j =>
      m.read (s.rip + BitVec.ofNat 64 j) == bytes[offset + j]!.toBitVec)
    some i) = _
  have address : base + BitVec.ofNat 64 offset = s.rip := by
    dsimp only [offset]
    have bits : BitVec.ofNat 64 (s.rip - base).toNat = s.rip - base := by
      rw [BitVec.ofNat_toNat]
      rfl
    rw [bits, BitVec.add_comm, BitVec.sub_add_cancel]
  have test (i : Instr) (fit : offset + i.len ≤ extent) :
      (List.range i.len).all (fun j =>
        m.read (s.rip + BitVec.ofNat 64 j) == bytes[offset + j]!.toBitVec) =
      (List.range i.len).all (fun j =>
        s.mem.read (s.rip + BitVec.ofNat 64 j) == bytes[offset + j]!.toBitVec) := by
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true, List.all_eq_true]
    exact forall_congr' (fun j => imp_congr_right (fun present => by
      have inside := List.mem_range.mp present
      have permission : scope.protected (s.rip + BitVec.ofNat 64 j) := by
        rw [← address, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact code _ (by omega)
      rw [same _ permission]))
  unfold fetch
  change _ = (do
    guard (offset ∈ offsets)
    let i ← decode bytes offset
    guard (offset + i.len ≤ extent)
    guard ((List.range i.len).all fun j =>
      s.mem.read (s.rip + BitVec.ofNat 64 j) == bytes[offset + j]!.toBitVec)
    some i)
  by_cases present : offset ∈ offsets
  · simp only [present, guard_true, pure]
    cases decode bytes offset with
    | none => rfl
    | some i =>
      change (do
        guard (offset + i.len ≤ extent)
        guard ((List.range i.len).all fun j => m.read (s.rip + BitVec.ofNat 64 j) == bytes[offset + j]!.toBitVec)
        some i) = (do
        guard (offset + i.len ≤ extent)
        guard ((List.range i.len).all fun j => s.mem.read (s.rip + BitVec.ofNat 64 j) == bytes[offset + j]!.toBitVec)
        some i)
      by_cases fit : offset + i.len ≤ extent
      · rw [test i fit]
      · simp [fit]
  · simp [present]

end Discv5.PacketDecode.X86_64
