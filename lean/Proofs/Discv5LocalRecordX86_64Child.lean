import Proofs.Discv5LocalRecordX86_64Copy

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress)

set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 1250000

def copyTrace (s : Cpu) : List Discv5.Copy.X86_64.Observation :=
  Discv5.Copy.X86_64.callTrace (copyPC s.rip) (payload s).base (origin s).base
    (spillAddress s 8) (originSize s)

theorem exact_copy {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) :
    Discv5.Copy.X86_64.Completed (copyEntryState s)
      (Discv5.Copy.X86_64.afterCall (copyEntryState s)) (copyTrace s) := by
  let c := copyEntryState s
  have valid : Discv5.Copy.X86_64.Entry g c := copy_entry entry fits
  refine ⟨?_, rfl⟩
  apply Discv5.Copy.X86_64.replay c valid.live valid.dfClear valid.loaded valid.canonicalReturn
  · intro off seen equal
    apply valid.externalReturn
    change (Discv5.Copy.X86_64.code c).Contains (c.mem.readSize .q c.regs.rsp)
    rw [equal]
    have bound : off < 9 := by
      simp [Discv5.Copy.X86_64.offsets] at seen
      omega
    exact offset_in valid.codeValid bound
  · intro i hi j hj eq
    exact valid.separateCode _ (offset_in valid.codeValid hj) (eq.symm ▸ offset_in valid.destinationValid hi)
  · intro i hi j hj eq
    exact valid.separateStack _ (offset_in valid.stackValid hj) (eq.symm ▸ offset_in valid.destinationValid hi)
  · intro i hi j hj eq
    exact valid.separate _ (offset_in valid.sourceValid hj) (eq.symm ▸ offset_in valid.destinationValid hi)

private theorem read_agrees {m n : Mem} (base : Address) (width : Nat)
    (agree : ∀ i < width, m.read (base + BitVec.ofNat 64 i) = n.read (base + BitVec.ofNat 64 i)) :
    Discv5.Copy.X86_64.readBytes m base width = Discv5.Copy.X86_64.readBytes n base width := by
  induction width generalizing base with
  | zero => rfl
  | succ k ih =>
    have next (i : Nat) (hi : i < k) :
        m.read (base + 1#64 + BitVec.ofNat 64 i) = n.read (base + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact agree _ (by omega)
    have first := agree 0 (by omega)
    rw [BitVec.add_zero] at first
    change m.read base :: Discv5.Copy.X86_64.readBytes m (base + 1#64) k =
      n.read base :: Discv5.Copy.X86_64.readBytes n (base + 1#64) k
    rw [first, ih _ next]

theorem copy_source_unchanged {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) :
    Discv5.Copy.X86_64.readBytes (copyEntryState s).mem (origin s).base (originSize s) = sourceBytes s := by
  apply read_agrees
  intro i hi
  exact origin_stable entry (payload_frames entry fits).2.2
    (offset_in (entry.inputValid (origin s) (by simp [sources])) hi)

def copiedState (s : Cpu) : Cpu := Discv5.Copy.X86_64.afterCall (copyEntryState s)

theorem copied_memory {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) :
    (copiedState s).mem = Discv5.Copy.X86_64.writeBytes (copyEntryState s).mem (payload s).base (sourceBytes s) := by
  have src := copy_source_unchanged entry fits
  change Discv5.Copy.X86_64.writeBytes (copyEntryState s).mem (payload s).base
    (Discv5.Copy.X86_64.readBytes (copyEntryState s).mem (origin s).base (originSize s)) = _
  rw [src]

theorem copy_finished {g : Grants} {s : Cpu} (checked : CheckedCopy) (entry : Entry g s) (fits : Fits s) :
    Discv5.Copy.X86_64.Completed (copyEntryState s) (copiedState s) (copyTrace s) ∧
      (copyTrace s).length = originSize s + 4 := by
  have done := exact_copy entry fits
  have finish := (checked.termination g (copyEntryState s) (copy_entry entry fits)).2.1
    (copiedState s) (copyTrace s) done
  exact ⟨done, finish.2⟩

end Discv5.LocalRecord.X86_64
