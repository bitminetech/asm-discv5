import Proofs.Discv5ReqidOutX86_64Step
import Proofs.Discv5RLPBytesX86_64Replay

namespace Discv5.ReqidOut.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged spillAddress)

theorem source_nat {a : Authority} {s : Cpu} (entry : Entry a s) : (source s).toNat = (scratch s).toNat + 0x40 := by
  have cap := entry.scratchValid
  unfold destinationOffset at cap
  unfold source sourceOffset
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x40 < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem destination_nat {a : Authority} {s : Cpu} (entry : Entry a s) :
    (destination s).toNat = (scratch s).toNat + 0x2b08 := by
  have cap := entry.scratchValid
  unfold destinationOffset at cap
  unfold destination destinationOffset
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x2b08 < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem length_nat {a : Authority} {s : Cpu} (entry : Entry a s) :
    (lengthAddress s).toNat = (scratch s).toNat + 0x48 := by
  have cap := entry.scratchValid
  unfold destinationOffset at cap
  unfold lengthAddress lengthOffset
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 0x48 < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem input_valid {a : Authority} {s : Cpu} (entry : Entry a s) : (input s).Valid := by
  change (source s).toNat + (length s).toNat ≤ 2^64
  rw [source_nat entry]
  have cap := entry.scratchValid
  have bound := entry.lengthBound
  unfold destinationOffset at *
  simp only [requestIdCapacity_eq] at *
  omega

theorem length_valid {a : Authority} {s : Cpu} (entry : Entry a s) : (lengthLoan s).Valid := by
  change (lengthAddress s).toNat + 8 ≤ 2^64
  rw [length_nat entry]
  have cap := entry.scratchValid
  unfold destinationOffset at cap
  omega

theorem output_nowrap {a : Authority} {s : Cpu} (entry : Entry a s) :
    (output s).base.toNat + (output s).size < 2^64 := by
  change (destination s).toNat + (encoded s).length < 2^64
  rw [destination_nat entry]
  exact entry.scratchValid

theorem input_output {a : Authority} {s : Cpu} (entry : Entry a s) : (input s).Disjoint (output s) := by
  intro a read write
  have r : a.toNat < (source s).toNat + (length s).toNat := read.2
  have w : (destination s).toNat ≤ a.toNat := write.1
  rw [source_nat entry] at r
  rw [destination_nat entry] at w
  have n := entry.lengthBound
  rw [requestIdCapacity_eq] at n
  omega

theorem length_read_eq {auth : Authority} {s : Cpu} (entry : Entry auth s)
    {m : Mem} (unchanged : ∀ p, ¬(stack s).Contains p → m.read p = s.mem.read p) :
    m.readSize .q (lengthAddress s) = length s := by
  apply read_word_unchanged
  intro i hi
  exact unchanged _ (fun hit => entry.stackSeparate (lengthLoan s) (by simp) _
    (offset_in (length_valid entry) hi) hit)

theorem readBytes_eq {m n : Mem} (p : Address) (count : Nat)
    (bytes : ∀ i < count, m.read (p + BitVec.ofNat 64 i) = n.read (p + BitVec.ofNat 64 i)) :
    RLPBytes.X86_64.readBytes m p count = RLPBytes.X86_64.readBytes n p count := by
  induction count generalizing p with
  | zero => rfl
  | succ count ih =>
    have head : m.read p = n.read p := by simpa using bytes 0 (by omega)
    change m.read p :: RLPBytes.X86_64.readBytes m (p + 1) count =
      n.read p :: RLPBytes.X86_64.readBytes n (p + 1) count
    rw [head]
    congr 1
    apply ih
    intro i hi
    rw [BitVec.add_assoc]
    change m.read (p + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)) =
      n.read (p + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i))
    simpa only [BitVec.ofNat_add] using bytes (1 + i) (by omega)

theorem identifier_same {auth : Authority} {s : Cpu} (entry : Entry auth s)
    {m : Mem} (frame : Frame s m) :
    RLPBytes.X86_64.readBytes m (source s) (length s).toNat = identifier s := by
  apply readBytes_eq
  intro i hi
  have hit : (input s).Contains (source s + BitVec.ofNat 64 i) := offset_in (input_valid entry) hi
  exact frame _
    (fun inStack => entry.stackSeparate (input s) (by simp) _ hit inStack)
    (input_output entry _ hit)

theorem Frame.continuation {auth : Authority} {s : Cpu} {m : Mem} (entry : Entry auth s)
    (frame : Frame s m) : m.readSize .q s.regs.rsp = continuation s := by
  apply read_word_unchanged
  intro i hi
  have hit : (returnSlot s).Contains (s.regs.rsp + BitVec.ofNat 64 i) :=
    offset_in entry.returnSlotValid hi
  exact frame _ (fun inStack => entry.stackSeparate (returnSlot s) (by simp) _ hit inStack)
    (entry.outputSeparate (returnSlot s) (by simp) _ hit)

private theorem write_outside (m : Mem) (base p : Address) (bytes : List (BitVec 8))
    (apart : ∀ i < bytes.length, base + BitVec.ofNat 64 i ≠ p) :
    (RLPBytes.X86_64.writeBytes m base bytes).read p = m.read p := by
  induction bytes generalizing m base with
  | nil => rfl
  | cons byte rest ih =>
    change (RLPBytes.X86_64.writeBytes (m.write base byte) (base + 1) rest).read p = _
    have front : base ≠ p := by simpa using apart 0 (by simp)
    rw [ih]
    · exact Mem.read_write_ne m base p byte (Ne.symm front)
    · intro i hi
      rw [BitVec.add_assoc]
      change base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i) ≠ p
      rw [← BitVec.ofNat_add]
      exact apart (1 + i) (by simp; omega)

theorem output_outside {auth : Authority} {s : Cpu} (entry : Entry auth s) (m : Mem)
    {p : Address} (outside : ¬(output s).Contains p) :
    (RLPBytes.X86_64.writeBytes m (destination s) (encoded s)).read p = m.read p := by
  apply write_outside
  intro i hi eq
  exact outside (eq ▸ offset_in (Nat.le_of_lt (output_nowrap entry)) hi)

theorem StackFrame.encode {auth : Authority} {s : Cpu} (entry : Entry auth s) {m : Mem}
    (frame : StackFrame s m) :
    StackFrame s (RLPBytes.X86_64.writeBytes m (destination s) (encoded s)) := by
  refine ⟨fun p stack out => (output_outside entry m out).trans (frame.outside p stack out), ?_⟩
  intro k hi
  rw [← frame.saved k hi]
  apply read_word_unchanged
  intro i inside
  apply output_outside entry
  intro out
  exact entry.stackSeparate (output s) (by simp) _ out
    (slot_inside entry (by omega : 0 < k + 1) (by omega : k + 1 ≤ 8) inside)

theorem read_encoded (m : Mem) (base : Address) (bytes : List (BitVec 8))
    (fit : bytes.length ≤ 2^64) :
    RLPBytes.X86_64.readBytes (RLPBytes.X86_64.writeBytes m base bytes) base bytes.length = bytes := by
  induction bytes generalizing m base with
  | nil => rfl
  | cons byte tail ih =>
    let next := base + 1#64
    let written := RLPBytes.X86_64.writeBytes (m.write base byte) next tail
    change written.read base :: RLPBytes.X86_64.readBytes written next tail.length = byte :: tail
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

end Discv5.ReqidOut.X86_64
