import Proofs.Discv5NodeAddX86_64InstallFields

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem copy_read_congr {a b : Mem} {p : Address} {n : Nat}
    (same : ∀ i < n, a.read (p + BitVec.ofNat 64 i) = b.read (p + BitVec.ofNat 64 i)) :
    Discv5.Copy.X86_64.readBytes a p n = Discv5.Copy.X86_64.readBytes b p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Discv5.Copy.X86_64.readBytes]
    have head := same 0 (by omega)
    simp only [BitVec.add_zero] at head
    rw [head]
    congr 1
    apply ih
    intro i hi
    have next := same (i + 1) (by omega)
    have addr : (p + 1#64) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) := by
      rw [BitVec.add_assoc, show (1#64 : Address) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
    change a.read ((p + 1#64) + BitVec.ofNat 64 i) = b.read ((p + 1#64) + BitVec.ofNat 64 i)
    rwa [addr]

theorem copy4_source_original {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s) :
    Discv5.Copy.X86_64.readBytes (copy4Call initial ready s).mem (payloadBase initial) (recordLength initial) =
      Discv5.Copy.X86_64.readBytes initial.mem (payloadBase initial) (recordLength initial) := by
  apply copy_read_congr
  intro i hi
  have member : recordPayload initial ∈ readRegions initial := by simp [readRegions]
  have pos : (recordPayload initial).Contains (payloadBase initial + BitVec.ofNat 64 i) :=
    Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) hi
  apply copy4_mem_frame entry zeroFacts facts
  · intro hit; exact entry.payloadSeparate _ hit pos
  · intro hit; exact entry.portableSeparate (tableLoan initial) (by simp) (recordPayload initial)
      (List.mem_append_left _ (by simp)) _ hit pos
  · intro hit; exact entry.portableSeparate (refreshLoan initial) (by simp) (recordPayload initial)
      (List.mem_append_left _ (by simp)) _ hit pos

theorem enr_outside {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    {p : Address} (pos : (enrInput initial).Contains p) :
    ¬(stack initial).Contains p ∧ ¬(tableLoan initial).Contains p ∧ ¬(refreshLoan initial).Contains p := by
  have member : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have ne : enrInput initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 128 = 192 at h; omega
  refine ⟨?_, ?_, ?_⟩
  · intro hit; exact entry.stackSeparate _ (List.mem_append_left _ member) ne _ hit pos
  · intro hit; exact entry.portableSeparate (tableLoan initial) (by simp) (enrInput initial)
      (List.mem_append_left _ (by simp)) _ hit pos
  · intro hit; exact entry.portableSeparate (refreshLoan initial) (by simp) (enrInput initial)
      (List.mem_append_left _ (by simp)) _ hit pos

theorem copy1_source_original {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : Copy1Ready initial ready final) :
    Discv5.Copy.X86_64.readBytes (copy1Call initial ready final).mem (enrBase initial) 32 =
      Discv5.Copy.X86_64.readBytes initial.mem (enrBase initial) 32 := by
  apply copy_read_congr
  intro i hi
  have member : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have pos : (enrInput initial).Contains (enrBase initial + BitVec.ofNat 64 i) :=
    Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (by change i < 128; omega)
  have away := enr_outside entry pos
  exact copy1_mem_frame entry facts away.1 away.2.1 away.2.2

theorem copy2_source_original {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (facts : Copy2Ready initial ready out) :
    Discv5.Copy.X86_64.readBytes (copy2Call initial out).mem (enrBase initial + 32#64) 33 =
      Discv5.Copy.X86_64.readBytes initial.mem (enrBase initial + 32#64) 33 := by
  apply copy_read_congr
  intro i hi
  have member : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have pos := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 32+i < 128 by omega)
  have inside : (enrInput initial).Contains ((enrBase initial+32#64)+BitVec.ofNat 64 i) := by
    simpa [enrInput, BitVec.ofNat_add, BitVec.add_assoc] using pos
  have away := enr_outside entry inside
  exact copy2_mem_frame entry facts away.1 away.2.1 away.2.2

end Discv5.NodeAdd.X86_64
