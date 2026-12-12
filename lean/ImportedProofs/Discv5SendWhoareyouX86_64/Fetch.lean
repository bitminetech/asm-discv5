import ImportedProofs.Discv5SendWhoareyouX86_64.Calls

namespace Discv5.SendWhoareyou.X86_64

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option cbv.warning false

private def displacement (word : UInt32) : List UInt8 :=
  [UInt8.ofNat (word.toNat / 256^0), UInt8.ofNat (word.toNat / 256),
    UInt8.ofNat (word.toNat / 256^2), UInt8.ofNat (word.toNat / 256^3)]

private def linkedImage (a b c d e : List UInt8) : Array UInt8 :=
  (archiveTemplate.toList.take 95 ++ a ++
    (archiveTemplate.toList.drop 99).take 14 ++ b ++
    (archiveTemplate.toList.drop 117).take 45 ++ c ++
    (archiveTemplate.toList.drop 166).take 14 ++ d ++
    (archiveTemplate.toList.drop 184).take 8 ++ e ++ archiveTemplate.toList.drop 196).toArray

private theorem linkedImage_of_words (edges : CallWords) :
    image edges = linkedImage (displacement edges.copyHeader) (displacement edges.maskHeader)
      (displacement edges.copyIV) (displacement edges.copyMasked) (displacement edges.send) := by
  cbv

theorem image_size (edges : CallWords) : (image edges).size = extent := by
  rw [linkedImage_of_words]
  cbv

theorem Fragment.decoded_linked (fragment : Fragment) (edges : CallWords) :
    fragment.sites.map (fun off => decode (decodedBytes edges off) off) =
      fragment.instructions.map some := by
  have fixed : ∀ off ∈ fragment.sites, off ∉ calls := by
    cases fragment <;> decide +kernel
  rw [← fragment.decoded]
  apply List.map_congr_left
  intro off present
  rw [decodedBytes, if_neg (fixed off present)]

def Loaded (base : Val) (edges : CallWords) (memory : Mem) : Prop :=
  ∀ offset ∈ offsets, ∀ instruction,
    decode (decodedBytes edges offset) offset = some instruction →
    ∀ j < instruction.len,
      memory.read (base + BitVec.ofNat 64 (offset + j)) =
        (decodedBytes edges offset)[offset + j]!.toBitVec

def ExactLoaded (base : Val) (edges : CallWords) (memory : Mem) : Prop :=
  ∀ i < extent, memory.read (base + BitVec.ofNat 64 i) = (image edges)[i]!.toBitVec

private def localBytes (off : Nat) (op : Instr) : Bool :=
  (List.range op.len).all fun j =>
    decide (off + j < extent) &&
      calls.all fun site => !decide (site < off + j ∧ off + j ≤ site + 4)

private theorem static_bytes :
    offsets.all (fun off => if off ∈ calls then true
      else (decode archiveTemplate off).any (localBytes off)) = true := by
  decide +kernel

private theorem call_at_site {offset : Nat} (branch : offset ∈ calls) :
    ∃ call : Callee, call.site = offset := by
  simp only [calls, List.mem_cons, List.not_mem_nil, or_false] at branch
  rcases branch with rfl | rfl | rfl | rfl | rfl
  · exact ⟨.copyHeader, rfl⟩
  · exact ⟨.ctr, rfl⟩
  · exact ⟨.copyIV, rfl⟩
  · exact ⟨.copyMasked, rfl⟩
  · exact ⟨.sendPacket, rfl⟩

/-- The instruction fetch predicates follow from the resident linked image.
The unchanged scalar sites contain none of the five displacement fields. -/
theorem ExactLoaded.instruction_bytes {base copy ctr send : Val} {edges : CallWords} {memory : Mem}
    (resident : ExactLoaded base edges memory) (relocation : Relocations base copy ctr send edges) :
    Loaded base edges memory := by
  intro offset present instruction decoded j inside
  by_cases branch : offset ∈ calls
  · rw [decodedBytes, if_pos branch] at *
    obtain ⟨call, rfl⟩ := call_at_site branch
    have same := Option.some.inj (decoded.symm.trans (call.decoded relocation))
    subst instruction
    apply resident
    change j < 5 at inside
    cases call <;> simp only [Callee.site, extent] <;> omega
  · rw [decodedBytes, if_neg branch] at *
    have known := List.all_eq_true.mp static_bytes offset present
    simp only [branch, if_false, decoded, Option.any_some] at known
    have verified := Bool.and_eq_true_iff.mp (List.all_eq_true.mp known j (List.mem_range.mpr inside))
    have bound := of_decide_eq_true verified.1
    rw [resident _ bound, image_unchanged edges _ (fun site h => by
      intro overlaps
      have whole := List.all_eq_true.mp verified.2 site h
      simp only [decide_eq_true overlaps, Bool.not_true, Bool.false_eq_true] at whole) bound]

theorem fetch_loaded {base : Val} {edges : CallWords} {s : Cpu} {offset : Nat} {instruction : Instr}
    (pc : s.rip = base + BitVec.ofNat 64 offset) (present : offset ∈ offsets)
    (decoded : decode (decodedBytes edges offset) offset = some instruction) (fits : offset + instruction.len ≤ extent)
    (loaded : Loaded base edges s.mem) :
    fetch base edges s = some instruction := by
  have small : offset < 2^64 := by unfold extent at fits; omega
  unfold fetch
  rw [pc, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have bytes : (List.range instruction.len).all (fun j =>
      s.mem.read (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) ==
        (decodedBytes edges offset)[offset + j]!.toBitVec) = true := by
    rw [List.all_eq_true]
    intro j hj
    have endByte := List.mem_range.mp hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, loaded offset present instruction decoded j endByte, beq_self_eq_true]
  simp only [present, guard_true, decoded, pure]
  change (do
    guard (offset + instruction.len ≤ extent)
    guard (((List.range instruction.len).all fun j =>
      s.mem.read (base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) ==
        (decodedBytes edges offset)[offset+j]!.toBitVec) = true)
    some instruction) = some instruction
  simp only [fits, bytes, guard_true, pure]
  rfl

end Discv5.SendWhoareyou.X86_64
