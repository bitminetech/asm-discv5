import Proofs.Discv5CandidateInsertARM64Accept

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (readBytes readBytes_length readBytes_outside readBytes_append read_written writeBytes_append)
open Discv5.Bucket.ARM64 (offset_in read64_write64 read64_write64_disjoint wordBytes write64_bytes)
open Discv5.Zero.ARM64 (Within)

def loadCandidate (m : Memory) (base : Address) : Candidate :=
  ⟨readNode m base, m.read64 (base + 104#64)⟩

theorem byte_of_bytes (m : Memory) (base : Address) (n : Nat) {i : Nat}
    (bound : i < (readBytes m base n).length) :
    (readBytes m base n)[i] = m.read8 (base + BitVec.ofNat 64 i) := by
  induction n generalizing base i with
  | zero => simp [readBytes] at bound
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      have tail : i < (readBytes m (base + 1#64) n).length := by
        simpa [readBytes_length] using Nat.lt_of_succ_lt_succ (show i+1 < n+1 by simpa [readBytes_length] using bound)
      change (readBytes m (base + 1#64) n)[i] = _
      rw [ih (base + 1#64) tail, BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      rw [Nat.add_comm 1 i]

theorem read_bytes_eq {m n : Memory} {a b : Address} {width : Nat}
    (same : ∀ i < width, m.read8 (a + BitVec.ofNat 64 i) = n.read8 (b + BitVec.ofNat 64 i)) :
    readBytes m a width = readBytes n b width := by
  apply List.ext_getElem (by rw [readBytes_length, readBytes_length])
  intro i left right
  rw [byte_of_bytes m a width left, byte_of_bytes n b width right]
  exact same i (by simpa only [readBytes_length] using left)

theorem byte_agreement {m n : Memory} {a b : Address} {width : Nat}
    (same : readBytes m a width = readBytes n b width) (i : Nat) (bound : i < width) :
    m.read8 (a + BitVec.ofNat 64 i) = n.read8 (b + BitVec.ofNat 64 i) := by
  have left : i < (readBytes m a width).length := by rwa [readBytes_length]
  have right : i < (readBytes n b width).length := by rwa [readBytes_length]
  rw [← byte_of_bytes m a width left, ← byte_of_bytes n b width right]
  exact List.getElem_of_eq same left

theorem node_agreement {m n : Memory} {a b : Address} (same : readBytes m a 104 = readBytes n b 104) :
    readNode m a = readNode n b := by
  have id : identifier m a = identifier n b := by
    apply identifier_eq_of_bytes
    intro i width
    exact byte_agreement same i (by omega)
  have content : readBytes m (a + 32#64) 72 = readBytes n (b + 32#64) 72 := by
    apply read_bytes_eq
    intro i within
    rw [BitVec.add_assoc, BitVec.add_assoc, show 32#64 = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
    exact byte_agreement same (32+i) (by omega)
  change Node.mk (identifier m a) (readBytes m (a + 32#64) 72) = _
  rw [id, content]
  rfl

theorem candidate_agreement {m n : Memory} {a b : Address} (same : readBytes m a 112 = readBytes n b 112) :
    loadCandidate m a = loadCandidate n b := by
  have peer : readNode m a = readNode n b := by
    apply node_agreement
    apply read_bytes_eq
    intro j width
    exact byte_agreement same j (by omega)
  have status : m.read64 (a+104#64) = n.read64 (b+104#64) := by
    have octet (j : Nat) (within : j < 8) :
        m.read8 (a + 104#64 + BitVec.ofNat 64 j) = n.read8 (b + 104#64 + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, show 104#64 = BitVec.ofNat 64 104 from rfl, ← BitVec.ofNat_add]
      exact byte_agreement same (104+j) (by omega)
    unfold Memory.read64
    rw [octet 0 (by decide), octet 1 (by decide), octet 2 (by decide), octet 3 (by decide),
       octet 4 (by decide), octet 5 (by decide), octet 6 (by decide), octet 7 (by decide)]
  unfold loadCandidate
  rw [peer, status]

theorem installed_count (initial : State) (i : Nat) (m : Memory) :
    count (initial.setMem (installed initial i m)) = min (count initial+1) capacity := by
  change ((installed initial i m).read64 (countAddress initial)).toNat = _
  unfold installed
  rw [read64_write64]
  unfold nextCount
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by decide))

theorem slots_disjoint_within {initial : State} (entry : Entry initial) {i j : Nat}
    (left : i < capacity) (right : j < capacity) (different : i ≠ j) {p : Address}
    (one : Within (slot initial i) 112 p) (two : Within (slot initial j) 112 p) : False := by
  obtain ⟨a, leftBound, atLeft⟩ := one
  obtain ⟨b, rightBound, atRight⟩ := two
  have leftInside := atLeft.symm ▸ offset_in (slot_valid entry left) leftBound
  have rightInside := atRight.symm ▸ offset_in (slot_valid entry right) rightBound
  rcases Nat.lt_or_gt_of_ne different with before | after
  · exact slots_separate entry left right before p leftInside rightInside
  · exact slots_separate entry right left after p rightInside leftInside

theorem installed_other {initial : State} (entry : Entry initial) {i j : Nat} (iBound : i < capacity)
    (jBound : j < capacity) (different : j ≠ i) (m : Memory) :
    slotBytes initial (installed initial i m) j = slotBytes initial (movedMemory initial i m) j := by
  unfold slotBytes installed
  rw [write64_bytes, readBytes_outside]
  · rw [write64_bytes, readBytes_outside]
    · unfold withPeer
      apply readBytes_outside
      intro p reader changed
      rw [readBytes_length] at changed
      exact slots_disjoint_within entry jBound iBound different reader (changed.prefix (by decide))
    · intro p reader changed
      rw [word_bytes_length] at changed
      exact slots_disjoint_within entry jBound iBound different reader (status_in_slot initial i changed)
  · intro p reader changed
    rw [word_bytes_length] at changed
    exact count_slot_separate entry jBound changed reader

theorem installed_candidate {initial : State} (entry : Entry initial) {i : Nat} (bound : i < capacity)
    {m : Memory} (data : DataFrame initial m) :
    loadCandidate (installed initial i m) (slot initial i) = ⟨readNode initial.mem (node initial), 0⟩ := by
  let moved := movedMemory initial i m
  let bytes := readBytes moved (node initial) 104
  let target := slot initial i
  let cleared := (moved.writeBytes target bytes).write64 (target + 104#64) 0
  have width : bytes.length = 104 := readBytes_length _ _ _
  have combined : (bytes ++ wordBytes 0).length = 112 := by rw [List.length_append, width, word_bytes_length]
  have all : readBytes cleared target 112 = bytes ++ wordBytes 0 := by
    have write := writeBytes_append moved target bytes (wordBytes 0)
    rw [width] at write
    change readBytes ((moved.writeBytes target bytes).write64 (target + 104#64) 0) target 112 = _
    rw [write64_bytes, ← write]
    have full := read_written moved target (bytes ++ wordBytes 0) (by rw [combined]; decide)
    rwa [combined] at full
  have front : readBytes cleared target 104 = bytes := by
    have result := congrArg (List.take 104) all
    rw [show 112 = 104+8 from rfl, readBytes_append,
      List.take_append_of_le_length (by simp only [readBytes_length, Nat.le_refl]),
      List.take_append_of_le_length (by simp only [width, Nat.le_refl]),
      List.take_of_length_le (by simp only [readBytes_length, Nat.le_refl]),
      List.take_of_length_le (by simp only [width, Nat.le_refl])] at result
    exact result
  have movedFrame : DataFrame initial moved := shiftTail_frame entry data _ _ (shiftTop_bounded initial)
  have source : bytes = readBytes initial.mem (node initial) 104 := by
    apply read_bytes_eq
    intro j within
    have nodeByte := offset_in entry.nodeValid within
    have apart := entry.writableSeparate (nodeLoan initial) (by simp)
    have equal : moved.cells (node initial + BitVec.ofNat 64 j) = initial.mem.cells (node initial + BitVec.ofNat 64 j) :=
      movedFrame.outside _ (apart.1 _ nodeByte) (apart.2 _ nodeByte)
    unfold Memory.read8
    rw [equal]
  have finalFront : readBytes (installed initial i m) target 104 = bytes := by
    change readBytes (cleared.write64 (countAddress initial) (nextCount initial)) target 104 = _
    rw [write64_bytes, readBytes_outside]
    · exact front
    · intro p read wrote
      rw [word_bytes_length] at wrote
      exact count_slot_separate entry bound wrote (read.prefix (by decide))
  have finalStatus : (installed initial i m).read64 (target+104#64) = 0#64 := by
    change (cleared.write64 (countAddress initial) (nextCount initial)).read64 (target+104#64) = _
    rw [read64_write64_disjoint]
    · exact read64_write64 _ _ _
    · intro j within counted
      exact count_slot_separate entry bound counted (status_in_slot initial i ⟨j, within, rfl⟩)
  unfold loadCandidate
  rw [node_agreement (finalFront.trans source), finalStatus]
  rfl

end Discv5.CandidateInsert.ARM64
