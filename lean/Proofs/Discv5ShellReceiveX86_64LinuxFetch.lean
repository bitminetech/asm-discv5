import Proofs.Discv5ShellReceiveX86_64LinuxReplay
import Proofs.Discv5BucketX86_64Prologue
import Requirements.Discv5ShellReceiveX86_64LinuxEntry

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (writeN_outside spillAddress spills offset_in)

theorem slot_bounds : ∀ i : Slot, offsets[i.val]! + widths[i.val]! ≤ image.length := by
  decide +kernel

private theorem slot_nonempty : ∀ i : Slot, 0 < widths[i.val]! := by decide +kernel

theorem inText {s : Cpu} (valid : (text s.rip).Valid) (i : Slot) :
    (text s.rip).Contains (pcAt s.rip i) := by
  exact offset_in valid (by change offsets[i.val]! < image.length; have := slot_bounds i; have := slot_nonempty i; omega)

theorem actual_fetch {g table socket deadline s t} (e : Entry g table socket deadline s)
    (frame : Frame s t) (i : Slot) (pc : t.rip = pcAt s.rip i) :
    fetch t widths[i.val]! = bytesAt i := by
  unfold fetch bytesAt
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
    have fit := slot_bounds i
    omega
  · intro j hj hk
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [pc]
    have fit : offsets[i.val]! + j < image.length := by
      have b := slot_bounds i
      simp only [List.length_map, List.length_range] at hj
      omega
    change UInt8.ofBitVec
      (t.mem.read (s.rip + BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 j)) =
      image[offsets[i.val]! + j]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, frame, e.loaded _ fit]
    · rw [getElem!_pos image _ fit]
    · exact e.codeApart _ (.inl (offset_in e.codeValid fit))

theorem ordinary_step {g table socket deadline s t u} (e : Entry g table socket deadline s)
    (i : Slot) (insn : Instr) (meaning : instruction i = .user insn)
    (live : t.ms = none) (frame : Frame s t) (pc : t.rip = pcAt s.rip i)
    (retired : step insn t = u) :
    Replay s.rip (continuation s) s.regs.rsp t [.user (observe t insn)] [] u := by
  have running : t.rip ≠ continuation s := by
    intro same
    exact e.returnOutside (.inl (same ▸ (pc.symm ▸ inText e.codeValid i)))
  have bytes := actual_fetch e frame i pc
  have decoded : decode (fetch t widths[i.val]!) = some (.user insn) := by
    rw [bytes, image_decode i, meaning]
  exact .ordinary i insn live running pc bytes decoded retired (.done u)

theorem stack_span {g table socket deadline s} (e : Entry g table socket deadline s)
    {width off i : Nat} (room : width ≤ 248) (fit : off + i < width) :
    (frame s.regs.rsp).Contains (s.regs.rsp - BitVec.ofNat 64 width + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  have enough := e.stackRoom
  have max := s.regs.rsp.isLt
  have limb : (BitVec.ofNat 64 width).toNat = width := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have offsetNat : (BitVec.ofNat 64 (off + i)).toNat = off + i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have base : (s.regs.rsp - 248#64).toNat = s.regs.rsp.toNat - 248 :=
    BitVec.toNat_sub_of_le enough
  have target : (s.regs.rsp - BitVec.ofNat 64 width + BitVec.ofNat 64 off +
      BitVec.ofNat 64 i).toNat = s.regs.rsp.toNat - width + (off + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add,
      BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 width).toNat ≤ s.regs.rsp.toNat; rw [limb]; omega),
      limb, offsetNat, Nat.mod_eq_of_lt (by omega)]
  change (s.regs.rsp - 248#64).toNat ≤ _ ∧ _ < (s.regs.rsp - 248#64).toNat + 248
  rw [base, target]
  omega

theorem spill_span {g table socket deadline s} (e : Entry g table socket deadline s)
    {n i : Nat} (positive : 0 < n) (fit : n ≤ 31) (byte : i < 8) :
    (frame s.regs.rsp).Contains (spillAddress s n + BitVec.ofNat 64 i) := by
  simpa only [spillAddress, BitVec.add_zero] using
    stack_span e (width := 8 * n) (off := 0) (i := i) (by omega) (by omega)

theorem spill_frame {g table socket deadline s} (e : Entry g table socket deadline s)
    (n : Nat) (fit : n ≤ 6) (a : Val) (outside : ¬ Writes s a) :
    (spills s n).read a = s.mem.read a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j hj equal
    exact outside (equal ▸ .inl (spill_span e (by omega) (by omega) hj))

end Discv5.ShellReceive.X86_64.Linux
