import Proofs.Discv5ShellOpenX86_64MacOSReplay
import Proofs.Discv5BucketX86_64Prologue
import Requirements.Discv5ShellOpenX86_64MacOSEntry

namespace Discv5.ShellOpen.X86_64.MacOS

open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Bucket.X86_64 (writeN_outside spillAddress spills offset_in)

omit host in
theorem slot_bounds : ∀ i : Slot, offsets[i.val]! + widths[i.val]! ≤ mainImage.length := by
  decide +kernel

omit host in
private theorem slot_nonempty : ∀ i : Slot, 0 < widths[i.val]! := by decide +kernel

omit host in
theorem inText {s : Cpu} (valid : (text s.rip).Valid) (i : Slot) :
    (text s.rip).Contains (pcAt s.rip i) := by
  exact offset_in valid (by change offsets[i.val]! < mainImage.length; have := slot_bounds i; have := slot_nonempty i; omega)

theorem actual_fetch {g ep s t} (e : Entry g ep s)
    (frame : Frame s t) (i : Slot) (pc : t.rip = pcAt s.rip i) :
    fetch t widths[i.val]! = bytesAt i := by
  unfold fetch bytesAt
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
    have fit := slot_bounds i
    unfold mainImage at fit
    omega
  · intro j hj hk
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [pc]
    have fit : offsets[i.val]! + j < mainImage.length := by
      have b := slot_bounds i
      simp only [List.length_map, List.length_range] at hj
      omega
    change UInt8.ofBitVec
      (t.mem.read (s.rip + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j)) =
      mainImage[offsets[i.val]! + j]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, frame, e.loaded _ fit]
    · rw [getElem!_pos mainImage _ fit]
    · exact e.codeApart _ (.inl (offset_in e.codeValid fit))

theorem ordinary_step {c flags} {g ep s t u} (e : Entry g ep s)
    (i : Slot) (insn : Instr) (meaning : instruction i = insn)
    (live : t.ms = none) (frame : Frame s t) (pc : t.rip = pcAt s.rip i)
    (retired : step insn t = u) :
    Replay c flags s.rip (continuation s) s.regs.rsp t [.user (observe t insn)] [] u := by
  have running : t.rip ≠ continuation s := by
    intro same
    exact e.returnOutside (.inl (same ▸ (pc.symm ▸ inText e.codeValid i)))
  have bytes := actual_fetch e frame i pc
  have inst : decode (fetch t widths[i.val]!) = some insn := by
    rw [bytes, decoded i, meaning]
  exact .ordinary i insn live running pc bytes inst retired (.done u)

theorem stack_span {g ep s} (e : Entry g ep s)
    {width off i : Nat} (room : width ≤ 208) (fit : off + i < width) :
    (frame s.regs.rsp).Contains (s.regs.rsp - BitVec.ofNat 64 width + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  have enough := e.stackRoom
  have max := s.regs.rsp.isLt
  have limb : (BitVec.ofNat 64 width).toNat = width := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have offsetNat : (BitVec.ofNat 64 (off + i)).toNat = off + i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have base : (s.regs.rsp - 208#64).toNat = s.regs.rsp.toNat - 208 :=
    BitVec.toNat_sub_of_le enough
  have target : (s.regs.rsp - BitVec.ofNat 64 width + BitVec.ofNat 64 off +
      BitVec.ofNat 64 i).toNat = s.regs.rsp.toNat - width + (off + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add,
      BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 width).toNat ≤ s.regs.rsp.toNat; rw [limb]; omega),
      limb, offsetNat, Nat.mod_eq_of_lt (by omega)]
  change (s.regs.rsp - 208#64).toNat ≤ _ ∧ _ < (s.regs.rsp - 208#64).toNat + 208
  rw [base, target]
  omega

theorem spill_span {g ep s} (e : Entry g ep s)
    {n i : Nat} (positive : 0 < n) (fit : n ≤ 26) (byte : i < 8) :
    (frame s.regs.rsp).Contains (spillAddress s n + BitVec.ofNat 64 i) := by
  simpa only [spillAddress, BitVec.add_zero] using
    stack_span e (width := 8 * n) (off := 0) (i := i) (by omega) (by omega)

theorem spill_frame {g ep s} (e : Entry g ep s)
    (n : Nat) (fit : n ≤ 6) (a : Val) (outside : ¬ Writes s a) :
    (spills s n).read a = s.mem.read a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j hj equal
    exact outside (equal ▸ .inl (spill_span e (by omega) (by omega) hj))

end Discv5.ShellOpen.X86_64.MacOS
