import Requirements.Discv5ShellReceiveX86_64WindowsEntry
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline

theorem fetch_loaded {start : Val} {s : Cpu} {text : List UInt8}
    (loaded : Loaded s.mem start text) (off n : Nat) (fits : off + n ≤ text.length)
    (pc : s.rip = start + BitVec.ofNat 64 off) :
    fetch s n = (text.drop off).take n := by
  unfold fetch
  apply List.ext_getElem
  · simp [Discv5.ShellNow.X86_64.Windows.fetch, List.length_take, List.length_drop]
    omega
  · intro j inFetch _
    have jn : j < n := by simpa [Discv5.ShellNow.X86_64.Windows.fetch] using inFetch
    have inside : off + j < text.length := by omega
    simp only [Discv5.ShellNow.X86_64.Windows.fetch, List.getElem_map, List.getElem_range, pc,
      List.getElem_take, List.getElem_drop]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, loaded _ inside, getElem!_pos text _ inside]
    exact UInt8.ofNat_toNat ..

def Frame (owner s : Cpu) : Prop :=
  ∀ a, (∀ region ∈ ownerWrites owner, ¬region.Contains a) → s.mem.read a = owner.mem.read a

theorem stable_loaded {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (frame : Frame owner s)
    {text : List UInt8} {base : Val}
    (linked : ⟨base, text.length⟩ ∈ linkedCode owner) (loaded : Loaded owner.mem base text) :
    Loaded s.mem base text := by
  intro j fits
  let region : Region := ⟨base, text.length⟩
  have valid := entry.regionsValid region (by simp [region, linked])
  rw [frame]
  · exact loaded j fits
  · intro output writes
    exact entry.immutable region (by simp [region, linked]) output writes _
      (Discv5.Bucket.X86_64.offset_in valid fits)

private theorem wrapperShape : ∀ slot : Fin chunks.length,
    let off := offsets[slot.val]!
    let bytes := chunks[slot.val]!
    0 < bytes.length ∧ off + bytes.length ≤ body.length ∧
      (body.drop off).take bytes.length = bytes := by
  decide +kernel

theorem retire_wrapper {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (loaded : Loaded s.mem owner.rip body)
    (slot : Fin chunks.length) {instr : Instr} {error : Option UInt32}
    (running : s.ms = none) (pc : s.rip = (Site.wrapper slot).pc owner.rip)
    (decoded : decode (Site.wrapper slot).encoding = some instr)
    (loan : AccessLoan g owner s instr) :
    Replay g api owner socket s error [.nativeInstruction (observe s instr)] [] (step instr s) error := by
  let region : Region := ⟨owner.rip, body.length⟩
  have linked : region ∈ linkedCode owner := by simp [region, linkedCode, codeRegions]
  have valid := entry.regionsValid region (by simp [linked])
  obtain ⟨nonempty, fits, encoded⟩ := wrapperShape slot
  have inside : region.Contains s.rip := by
    rw [pc]
    exact Discv5.Bucket.X86_64.offset_in valid (by
      change offsets[slot.val]! < body.length
      omega)
  have notReturn : s.rip ≠ resume owner := fun same =>
    entry.resumeOutside region linked (same ▸ inside)
  have fetched : fetch s (Site.wrapper slot).encoding.length = (Site.wrapper slot).encoding :=
    (fetch_loaded loaded _ _ fits pc).trans encoded
  exact .instruction (.wrapper slot) instr running notReturn pc fetched decoded loan (.done _ _)

end Discv5.ShellReceive.X86_64.Windows
