import Proofs.Discv5CandidateInsertX86_64InsertRun

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (readBytes readBytes_length)
set_option maxRecDepth 4096

def loadCandidate (m : Mem) (base : Address) : Candidate :=
  ⟨readNode m base, m.readSize .q (base + 104#64)⟩

theorem byte_of_bytes (m : Mem) (base : Address) (n : Nat) {i : Nat}
    (bound : i < (readBytes m base n).length) :
    (readBytes m base n)[i] = m.read (base + BitVec.ofNat 64 i) := by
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

theorem byte_agreement {m n : Mem} {a b : Address} {width : Nat}
    (same : readBytes m a width = readBytes n b width) (i : Nat) (bound : i < width) :
    m.read (a + BitVec.ofNat 64 i) = n.read (b + BitVec.ofNat 64 i) := by
  have left : i < (readBytes m a width).length := by rwa [readBytes_length]
  have right : i < (readBytes n b width).length := by rwa [readBytes_length]
  rw [← byte_of_bytes m a width left, ← byte_of_bytes n b width right]
  exact List.getElem_of_eq same left

theorem node_agreement {m n : Mem} {a b : Address} (same : readBytes m a 104 = readBytes n b 104) :
    readNode m a = readNode n b := by
  have ids : identifier m a = identifier n b := by
    apply identifier_bytes.mpr
    intro i hi
    exact byte_agreement same i (by omega)
  have content : (List.range 72).map (fun i => m.read (a + 32#64 + BitVec.ofNat 64 i)) =
      (List.range 72).map (fun i => n.read (b + 32#64 + BitVec.ofNat 64 i)) := by
    apply List.map_congr_left
    intro i hi
    have bound := List.mem_range.mp hi
    rw [BitVec.add_assoc, BitVec.add_assoc, show (32#64 : Address) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
    exact byte_agreement same (32 + i) (by omega)
  unfold readNode
  rw [ids, content]

theorem candidate_agreement {m n : Mem} {a b : Address} (same : readBytes m a 112 = readBytes n b 112) :
    loadCandidate m a = loadCandidate n b := by
  have nodes : readNode m a = readNode n b := by
    apply node_agreement
    apply List.ext_getElem (by simp [readBytes_length])
    intro i left right
    rw [byte_of_bytes m a 104 left, byte_of_bytes n b 104 right]
    have h : i < 104 := by simpa [readBytes_length] using left
    exact byte_agreement same i (by omega)
  have octet (j : Nat) (within : j < 8) :
      m.read (a + 104#64 + BitVec.ofNat 64 j) = n.read (b + 104#64 + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, show (104#64 : Address) = BitVec.ofNat 64 104 from rfl, ← BitVec.ofNat_add]
    exact byte_agreement same (104+j) (by omega)
  have status : m.readSize .q (a+104#64) = n.readSize .q (b+104#64) := by
    simp only [Mem.readSize, Size.bytes, Mem.readN]
    have h0 : m.read (a + 104#64) = n.read (b + 104#64) := by simpa using octet 0 (by decide)
    have h1 : m.read (a + 105#64) = n.read (b + 105#64) := by simpa [BitVec.add_assoc] using octet 1 (by decide)
    have h2 : m.read (a + 106#64) = n.read (b + 106#64) := by simpa [BitVec.add_assoc] using octet 2 (by decide)
    have h3 : m.read (a + 107#64) = n.read (b + 107#64) := by simpa [BitVec.add_assoc] using octet 3 (by decide)
    have h4 : m.read (a + 108#64) = n.read (b + 108#64) := by simpa [BitVec.add_assoc] using octet 4 (by decide)
    have h5 : m.read (a + 109#64) = n.read (b + 109#64) := by simpa [BitVec.add_assoc] using octet 5 (by decide)
    have h6 : m.read (a + 110#64) = n.read (b + 110#64) := by simpa [BitVec.add_assoc] using octet 6 (by decide)
    have h7 : m.read (a + 111#64) = n.read (b + 111#64) := by simpa [BitVec.add_assoc] using octet 7 (by decide)
    simp [BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]
  unfold loadCandidate
  rw [nodes, status]

end Discv5.CandidateInsert.X86_64
