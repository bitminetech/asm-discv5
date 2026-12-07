import Proofs.Discv5LocalRecordX86_64Restore
import Proofs.Discv5CopyX86_64

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress read_write_word)
open Discv5.Action.X86_64 (region_subset)

set_option Elab.async false
set_option maxRecDepth 7000
set_option maxHeartbeats 1250000

abbrev CheckedCopy := Equal Discv5.Copy.X86_64.requirements

def copyResume (s : Cpu) : Address := sitePC s.rip 22

theorem copy_return_address (s : Cpu) :
    Discv5.Copy.X86_64.continuation (copyEntryState s) = copyResume s := by
  change (((copyArgs s).mem).writeSize .q (spillAddress s 8) (copyResume s)).readSize .q (spillAddress s 8) = _
  exact read_write_word _ _ _

theorem payload_valid {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) : (payload s).Valid := by
  have outer : (bufferRoot s).toNat + bufferSize s ≤ 2 ^ 64 := entry.bufferValid
  have fit : 24 + originSize s ≤ bufferSize s := fits
  by_cases nonempty : 0 < originSize s
  · change (bufferRoot s + 24#64).toNat + originSize s ≤ 2 ^ 64
    rw [BitVec.toNat_add_of_lt (show (bufferRoot s).toNat + 24 < 2^64 by omega)]
    change (bufferRoot s).toNat + 24 + originSize s ≤ 2^64
    omega
  · change (bufferRoot s + 24#64).toNat + originSize s ≤ 2^64
    have bound := (bufferRoot s + 24#64).isLt
    omega

theorem payload_subset {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) :
    ∀ a, (payload s).Contains a → (bufferLoan s).Contains a :=
  region_subset (group_span entry.bufferValid (off := 24) (n := originSize s) fits)

theorem copy_slot_subset (s : Cpu) :
    ∀ a, (Discv5.Copy.X86_64.stack (copyEntryState s)).Contains a → (stack s).Contains a := by
  intro a loc
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 8 at loc
  change (stack s).base.toNat ≤ a.toNat ∧ a.toNat < (stack s).base.toNat + 64
  omega

theorem text_stable {g : Grants} {s : Cpu} {m : Mem} (entry : Entry g s) (frame : AuthorityFrame s m)
    {r : Region} (text : r ∈ textRegions s) {p : Address} (inside : r.Contains p) : m.read p = s.mem.read p := by
  exact frame p (entry.stackApart r (by simp [text]) p inside)
    (entry.bufferApart r (by simp [immutable, text]) p inside)

theorem origin_stable {g : Grants} {s : Cpu} {m : Mem} (entry : Entry g s) (frame : AuthorityFrame s m)
    {p : Address} (inside : (origin s).Contains p) : m.read p = s.mem.read p :=
  frame p (entry.stackApart (origin s) (by simp [sources]) p inside)
    (entry.bufferApart (origin s) (by simp [immutable]) p inside)

theorem copy_entry {g : Grants} {s : Cpu} (entry : Entry g s) (fits : Fits s) :
    Discv5.Copy.X86_64.Entry g (copyEntryState s) := by
  let c := copyEntryState s
  have out : Discv5.Copy.X86_64.destination c = payload s := rfl
  have src : Discv5.Copy.X86_64.source c = origin s := rfl
  have ret := copy_return_address s
  have frame := (payload_frames entry fits).2.2
  have sp : c.regs.rsp.toNat = s.regs.rsp.toNat - 64 := spill_nat entry (by decide : 8 ≤ 8)
  have start := entry.stackLower
  have upper := s.regs.rsp.isLt
  have retIn : (callerCode s).Contains (copyResume s) :=
    offset_in (entry.codeValid (callerCode s) (by simp [textRegions])) (by decide : 78 < 95)
  have copyLoc : (copyPC s.rip).toNat = s.rip.toNat - 2528 := BitVec.toNat_sub_of_le entry.codeBelow
  have copiedCode : Discv5.Copy.X86_64.code c = copyCode s := rfl
  refine {
    loaded := ?_
    live := entry.running
    dfClear := entry.forward
    codeValid := copiedCode.symm ▸ entry.codeValid (copyCode s) (by simp [textRegions])
    sourceValid := src.symm ▸ entry.inputValid (origin s) (by simp [sources])
    destinationValid := out.symm ▸ payload_valid entry fits
    stackValid := by change c.regs.rsp.toNat + 8 ≤ 2^64; rw [sp]; omega
    separate := ?_
    separateCode := ?_
    separateStack := ?_
    stackAligned := by rw [sp]; have := entry.stackAligned; omega
    canonicalReturn := by rw [ret]; exact (entry.codeGrant (callerCode s) (by simp [textRegions]) _ retIn).2
    externalReturn := ?_
    returnExecutable := by rw [ret]; exact (entry.codeGrant (callerCode s) (by simp [textRegions]) _ retIn).1
    codeGrant := fun a h => (entry.codeGrant (copyCode s) (by simp [textRegions]) a (copiedCode ▸ h)).1
    sourceGrant := fun a h => (entry.inputGrant (origin s) (by simp [sources]) a (src ▸ h)).1
    stackGrant := fun a h => (entry.stackGrant a (copy_slot_subset s a h)).1
    destinationGrant := fun a h => (entry.bufferGrant a (payload_subset entry fits a (out ▸ h))).1
  }
  · unfold Discv5.Copy.X86_64.ImageLoaded
    change Discv5.Copy.X86_64.memoryImage (copyPC s.rip) c.mem = _
    rw [← entry.copyLoaded]
    unfold Discv5.Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro i hi
    have valid := entry.codeValid (copyCode s) (by simp [textRegions])
    exact congrArg UInt8.ofBitVec (text_stable entry frame (by simp [textRegions])
      (offset_in valid (List.mem_range.mp hi)))
  · rw [src, out]
    exact fun a h outHit => entry.bufferApart (origin s) (by simp [immutable]) a h (payload_subset entry fits a outHit)
  · rw [copiedCode, out]
    exact fun a h outHit => entry.bufferApart (copyCode s) (by simp [immutable, textRegions]) a h
      (payload_subset entry fits a outHit)
  · rw [out]
    exact fun a h outHit => entry.stackApart (bufferLoan s) (by simp) a (payload_subset entry fits a outHit)
      (copy_slot_subset s a h)
  · rw [ret, copiedCode]
    intro inside
    change (copyPC s.rip).toNat ≤ (copyResume s).toNat ∧
      (copyResume s).toNat < (copyPC s.rip).toNat + 9 at inside
    have below := entry.codeBelow
    have atCaller : s.rip.toNat ≤ (copyResume s).toNat := retIn.1
    omega

end Discv5.LocalRecord.X86_64
