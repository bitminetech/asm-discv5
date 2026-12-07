import Proofs.Discv5MsgFinishX86_64Step
import Proofs.Discv5CopyX86_64

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged spillAddress)

theorem source_nat {a : Authority} {s : Cpu} (entry : Entry a s) :
    (source s).toNat = (scratch s).toNat + payloadOffset := by
  have fit := entry.inputBound
  change (scratch s).toNat + 11016 + (length s).toNat < 2^64 at fit
  unfold source
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : payloadOffset < 2^64)]
  change ((scratch s).toNat + 11016) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega)]
  rfl

theorem destination_nat {a : Authority} {s : Cpu} (entry : Entry a s) :
    (destination s).toNat = (scratch s).toNat + messageOffset := by
  have fit := entry.inputBound
  change (scratch s).toNat + 11016 + (length s).toNat < 2^64 at fit
  unfold destination
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : messageOffset < 2^64)]
  change ((scratch s).toNat + 5472) % 2^64 = _
  rw [Nat.mod_eq_of_lt (by omega)]
  rfl

theorem input_valid {a : Authority} {s : Cpu} (entry : Entry a s) : (input s).Valid := by
  change (source s).toNat + (length s).toNat ≤ 2^64
  rw [source_nat entry]
  exact Nat.le_of_lt entry.inputBound

theorem output_capacity {a : Authority} {s : Cpu} (entry : Entry a s) : (output s).size ≤ 1304 := by
  have h := entry.lengthFits.2
  change 1 + (header (BitVec.ofNat 64 (length s).toNat)).length + (length s).toNat ≤ 1280 at h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  change 24 + 1 + (header (length s)).length + (length s).toNat ≤ 1304
  omega

theorem output_nowrap {a : Authority} {s : Cpu} (entry : Entry a s) :
    (output s).base.toNat + (output s).size < 2^64 := by
  change (destination s).toNat + (output s).size < 2^64
  rw [destination_nat entry]
  have size := output_capacity entry
  have fit := entry.inputBound
  change (scratch s).toNat + 11016 + (length s).toNat < 2^64 at fit
  change (scratch s).toNat + 5472 + (output s).size < 2^64
  omega

theorem output_slice {a : Authority} {s : Cpu} (entry : Entry a s) (off width : Nat)
    (fits : off + width ≤ (output s).size) :
    (Region.mk (destination s + BitVec.ofNat 64 off) width).Valid := by
  change (destination s + BitVec.ofNat 64 off).toNat + width ≤ 2^64
  have whole := output_nowrap entry
  change (destination s).toNat + (output s).size < 2^64 at whole
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem output_slice_sub {a : Authority} {s : Cpu} (entry : Entry a s) (off width : Nat)
    (fits : off + width ≤ (output s).size) {p : Address}
    (inside : (Region.mk (destination s + BitVec.ofNat 64 off) width).Contains p) :
    (output s).Contains p := by
  have whole := output_nowrap entry
  change (destination s).toNat + (output s).size < 2^64 at whole
  change (destination s + BitVec.ofNat 64 off).toNat ≤ p.toNat ∧
    p.toNat < (destination s + BitVec.ofNat 64 off).toNat + width at inside
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at inside
  change (destination s).toNat ≤ p.toNat ∧ p.toNat < (destination s).toNat + (output s).size
  omega

theorem input_output {a : Authority} {s : Cpu} (entry : Entry a s) : (input s).Disjoint (output s) := by
  intro p read write
  have r : (source s).toNat ≤ p.toNat := read.1
  have w : p.toNat < (destination s).toNat + (output s).size := write.2
  rw [source_nat entry] at r
  rw [destination_nat entry] at w
  change (scratch s).toNat + 11016 ≤ p.toNat at r
  change p.toNat < (scratch s).toNat + 5472 + (output s).size at w
  have n := output_capacity entry
  omega

theorem output_point {a : Authority} {s : Cpu} (entry : Entry a s) (off width : Nat)
    (fits : off + width ≤ (output s).size) (i : Nat) (hi : i < width) :
    (output s).Contains (destination s + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (Nat.le_of_lt (output_nowrap entry)) (by omega)

theorem readBytes_eq {m n : Mem} (p : Address) (count : Nat)
    (bytes : ∀ i < count, m.read (p + BitVec.ofNat 64 i) = n.read (p + BitVec.ofNat 64 i)) :
    Copy.X86_64.readBytes m p count = Copy.X86_64.readBytes n p count := by
  induction count generalizing p with
  | zero => rfl
  | succ count ih =>
    have head : m.read p = n.read p := by simpa using bytes 0 (by omega)
    change m.read p :: Copy.X86_64.readBytes m (p + 1) count =
      n.read p :: Copy.X86_64.readBytes n (p + 1) count
    rw [head]
    congr 1
    apply ih
    intro i hi
    rw [BitVec.add_assoc]
    change m.read (p + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)) =
      n.read (p + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i))
    simpa only [BitVec.ofNat_add] using bytes (1 + i) (by omega)

theorem payload_same {auth : Authority} {s : Cpu} (entry : Entry auth s)
    {m : Mem} (frame : Frame s m) :
    Copy.X86_64.readBytes m (source s) (length s).toNat = payload s := by
  apply readBytes_eq
  intro i hi
  have hit : (input s).Contains (source s + BitVec.ofNat 64 i) := offset_in (input_valid entry) hi
  exact frame _ (entry.stackSeparate (input s) (by simp) _ hit) (input_output entry _ hit)

theorem Frame.continuation {auth : Authority} {s : Cpu} {m : Mem} (entry : Entry auth s)
    (frame : Frame s m) : m.readSize .q s.regs.rsp = continuation s := by
  apply read_word_unchanged
  intro i hi
  have hit : (returnSlot s).Contains (s.regs.rsp + BitVec.ofNat 64 i) :=
    offset_in entry.returnSlotValid hi
  exact frame _ (fun inStack => entry.stackSeparate (returnSlot s) (by simp) _ hit inStack)
    (entry.outputSeparate (returnSlot s) (by simp) _ hit)

theorem write_outside (m : Mem) (base p : Address) (bytes : List (BitVec 8))
    (apart : ∀ i < bytes.length, base + BitVec.ofNat 64 i ≠ p) :
    (Copy.X86_64.writeBytes m base bytes).read p = m.read p := by
  induction bytes generalizing m base with
  | nil => rfl
  | cons byte rest ih =>
    change (Copy.X86_64.writeBytes (m.write base byte) (base + 1) rest).read p = _
    have front : base ≠ p := by simpa using apart 0 (by simp)
    rw [ih]
    · exact Mem.read_write_ne m base p byte (Ne.symm front)
    · intro i hi
      rw [BitVec.add_assoc]
      change base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i) ≠ p
      rw [← BitVec.ofNat_add]
      exact apart (1 + i) (by simp; omega)

theorem StackFrame.writeBytes {auth : Authority} {s : Cpu} (entry : Entry auth s) {m : Mem}
    (frame : StackFrame s m) (off : Nat) (bytes : List (BitVec 8))
    (fit : off + bytes.length ≤ (output s).size) :
    StackFrame s (Copy.X86_64.writeBytes m (destination s + BitVec.ofNat 64 off) bytes) := by
  have transfer (p : Address) (outside : ¬ (output s).Contains p) :
      (Copy.X86_64.writeBytes m (destination s + BitVec.ofNat 64 off) bytes).read p = m.read p := by
    apply write_outside
    intro i hi eq
    exact outside (eq ▸ output_point entry off _ fit i hi)
  refine ⟨fun p stk out => (transfer p out).trans (frame.outside p stk out), ?_⟩
  intro k hk
  rw [← frame.saved k hk]
  apply read_word_unchanged
  intro i hi
  apply transfer
  intro inOutput
  exact entry.stackSeparate (output s) (by simp) _ inOutput
    (slot_inside entry (by omega : 0 < k + 1) (by omega : k + 1 ≤ 8) hi)

theorem StackFrame.writeSize {auth : Authority} {s : Cpu} (entry : Entry auth s) {m : Mem}
    (frame : StackFrame s m) (width : Size) (off : Nat) (value : Address)
    (fit : off + width.bytes ≤ (output s).size) :
    StackFrame s (m.writeSize width (destination s + BitVec.ofNat 64 off) value) := by
  have transfer (p : Address) (outside : ¬ (output s).Contains p) :
      (m.writeSize width (destination s + BitVec.ofNat 64 off) value).read p = m.read p := by
    unfold Mem.writeSize
    apply Discv5.Bucket.X86_64.writeN_outside
    intro i hi eq
    exact outside (eq ▸ output_point entry off _ fit i hi)
  refine ⟨fun p stk out => (transfer p out).trans (frame.outside p stk out), ?_⟩
  intro k hk
  rw [← frame.saved k hk]
  apply read_word_unchanged
  intro i hi
  apply transfer
  intro inOutput
  exact entry.stackSeparate (output s) (by simp) _ inOutput
    (slot_inside entry (by omega : 0 < k + 1) (by omega : k + 1 ≤ 8) hi)

theorem read_encoded (m : Mem) (base : Address) (bytes : List (BitVec 8))
    (fit : bytes.length ≤ 2^64) :
    Copy.X86_64.readBytes (Copy.X86_64.writeBytes m base bytes) base bytes.length = bytes := by
  induction bytes generalizing m base with
  | nil => rfl
  | cons byte tail ih =>
    let next := base + 1#64
    let written := Copy.X86_64.writeBytes (m.write base byte) next tail
    change written.read base :: Copy.X86_64.readBytes written next tail.length = byte :: tail
    have front : written.read base = byte := by
      unfold written
      rw [write_outside, Mem.read_write_same]
      intro i hi hit
      unfold next at hit
      rw [BitVec.add_assoc] at hit
      change base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i) = base at hit
      rw [← BitVec.ofNat_add] at hit
      have zero : BitVec.ofNat 64 (1 + i) = 0#64 := by
        apply BitVec.add_right_inj base |>.mp
        rw [hit, BitVec.add_zero]
      have n := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_ofNat] at n
      have strict : 1 + i < 2^64 := by simp at fit; omega
      rw [Nat.mod_eq_of_lt strict] at n
      omega
    rw [front, ih (m.write base byte) next (by simp at fit; omega)]

end Discv5.MsgFinish.X86_64
