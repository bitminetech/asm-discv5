import ImportedProofs.Discv5ChallengeNew.X86_64.Function
import ImportedProofs.Discv5ChallengeNewReference

namespace Discv5.ChallengeNew.X86_64

open X86

private theorem readBytes_length (m : Mem) (base : Val) (n : Nat) :
    (Copy.X86_64.readBytes m base n).length = n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp [Copy.X86_64.readBytes, ih]

private theorem readBytes_agree (m : Mem) (base : Val) (bytes : List (BitVec 8))
    (same : ∀ i < bytes.length, m.read (base + BitVec.ofNat 64 i) = bytes[i]!) :
    bytes = Copy.X86_64.readBytes m base bytes.length := by
  apply List.ext_getElem
  · exact (readBytes_length _ _ _).symm
  · intro i hi hj
    calc
      _ = bytes[i]! := (getElem!_pos _ i hi).symm
      _ = m.read (base + BitVec.ofNat 64 i) := (same i hi).symm
      _ = (Copy.X86_64.readBytes m base bytes.length)[i]! := (copy_nth _ _ _ _ hi).symm
      _ = _ := getElem!_pos _ i hj

theorem Execution.packet {s t : Cpu} {sha d a} (entry : Entry s sha d a)
    (run : Execution s sha d a t) :
    packetBytes (ChallengeNew.packet (input s)) =
      .ok (Copy.X86_64.readBytes t.mem (clearAddress s) 63) := by
  have all : ∀ i < (reference (input s)).clear.length,
      t.mem.read (clearAddress s + BitVec.ofNat 64 i) = (reference (input s)).clear[i]! :=
    (run.functional entry).2.2.2.1
  have data := readBytes_agree t.mem (clearAddress s) (reference (input s)).clear all
  have clearLen : (reference (input s)).clear.length = 63 := clearBytes_length _ _ _ _
  exact (packet_agrees _).trans (congrArg Except.ok (data.trans (congrArg _ clearLen)))

end Discv5.ChallengeNew.X86_64
