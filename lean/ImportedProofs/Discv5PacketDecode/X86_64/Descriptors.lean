import ImportedProofs.Discv5PacketDecode.X86_64.MaskData

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

attribute [local irreducible] Mem.readSize Mem.writeSize

def wordAt (m : Mem) (base : Val) (off : Nat) : Val :=
  m.readSize .q (base + BitVec.ofNat 64 off)

private def putAt (m : Mem) (base : Val) (off : Nat) (value : Val) : Mem :=
  m.writeSize .q (base + BitVec.ofNat 64 off) value

private theorem wordAt_putAt_same (m : Mem) (base : Val) (off : Nat) (v : Val) :
    wordAt (putAt m base off v) base off = v :=
  Crypto.X86_64.read64_write64 _ _ _

private theorem wordAt_putAt_other (m : Mem) (base : Val) (rd wr : Nat) (v : Val)
    (rdFits : rd + 8 ≤ 2544) (wrFits : wr + 8 ≤ 2544)
    (apart : rd + 8 ≤ wr ∨ wr + 8 ≤ rd) :
    wordAt (putAt m base wr v) base rd = wordAt m base rd :=
  read_word_distinct m base v rd wr rdFits wrFits apart

structure DescriptorWords (m : Mem) (base count : Val) : Prop where
  capacity : wordAt m base 0 = 520#64
  offset : wordAt m base 8 = 24#64
  bytes : wordAt m base 16 = count
  destination : wordAt m base 520 = 520#64

theorem mask_descriptor_words (s : Cpu) :
    DescriptorWords (maskDescriptors s) (s.regs.get .rsp) (s.regs.get .rcx) := by
  let b := s.regs.get .rsp
  let m := putAt (putAt (putAt (putAt (putAt (putAt s.mem b 16 (s.regs.get .rcx))
    b 0 520) b 8 24) b 536 0) b 520 520) b 528 24
  have same : maskDescriptors s = m := by simp [maskDescriptors, m, putAt, b]
  rw [same]
  change DescriptorWords m b (s.regs.get .rcx)
  constructor <;> dsimp only [m] <;>
    simp (disch := decide) only [wordAt_putAt_same, wordAt_putAt_other] <;> rfl

theorem DescriptorWords.frame {before after : Mem} {sp count : Val} (fields : DescriptorWords before sp count)
    (same : ∀ off ∈ [0, 8, 16, 520], wordAt after sp off = wordAt before sp off) :
    DescriptorWords after sp count :=
  ⟨(same 0 (by decide)).trans fields.capacity, (same 8 (by decide)).trans fields.offset,
    (same 16 (by decide)).trans fields.bytes, (same 520 (by decide)).trans fields.destination⟩

theorem Entry.descriptor_word_frame {p : Program} {a : Authority} {initial before : Cpu} {after : Mem}
    {packet : ByteList} {node : EthLibPacket.Networking.Discv5.NodeId}
    (entry : Entry p a initial packet node) (prepared : MaskPrepared initial before packet)
    (fields : DescriptorWords before.mem (privateStack initial) (BitVec.ofNat 64 (maskInput packet.bytes).bytes.size))
    (copied : ∀ x, ¬(maskTarget initial packet).Contains x →
      after.read x = (CallState before p.copy).mem.read x) :
    DescriptorWords after (privateStack initial) (BitVec.ofNat 64 (maskInput packet.bytes).bytes.size) := by
  have part := mask_target_fits packet
  apply fields.frame
  intro off wanted
  unfold wordAt
  apply read_word_congr
  intro i fit
  rw [privateStack_base, BitVec.add_assoc, ← BitVec.ofNat_add]
  have member : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 520 := by simpa using wanted
  have fit8 : 1432 + off + 8 ≤ 2544 := by rcases member with rfl | rfl | rfl | rfl <;> decide
  have pos : (regionSlice (stackRegion initial) (1432 + off) 8).Contains
      ((stackRegion initial).base + BitVec.ofNat 64 (1432 + off + i)) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _
      (regionSlice_valid _ _ _ entry.stack_valid fit8) i fit
  have noSlot := regionSlices_disjoint (stackRegion initial) 1424 8 (1432 + off) 8
    entry.stack_valid (by omega) fit8
  have noMask : (regionSlice (stackRegion initial) (1432 + off) 8).Disjoint (maskTarget initial packet) := by
    rcases member with rfl | rfl | rfl | rfl
    · exact regionSlices_disjoint _ _ _ _ _ entry.stack_valid (by decide) part
    · exact regionSlices_disjoint _ _ _ _ _ entry.stack_valid (by decide) part
    · exact regionSlices_disjoint _ _ _ _ _ entry.stack_valid (by decide) part
    · intro x h
      have bound : 1456 + (maskInput packet.bytes).bytes.size ≤ 1952 := by
        rw [mask_input_count]; have := Nat.min_le_left 496 (packet.bytes.size - 16); omega
      exact regionSlices_disjoint _ 1456 _ 1952 8 entry.stack_valid bound (by change 1960 ≤ 2544; decide) x ⟨h.2, h.1⟩
  rw [copied _ (fun h => noMask _ ⟨pos, h⟩)]
  exact call_write_frame prepared.sp entry.child_slot_valid (fun h => noSlot _ ⟨h, pos⟩)

theorem mask_prefix_words {initial current before : Cpu} {packet : ByteList}
    (start : IvStart initial current packet) (sized : WellSized packet)
    (memory : before.mem = maskDescriptors (runLinear maskCount (runLinear setIV current))) :
    DescriptorWords before.mem (privateStack initial) (BitVec.ofNat 64 (maskInput packet.bytes).bytes.size) := by
  let ivDone := runLinear setIV current
  let counted := runLinear maskCount ivDone
  obtain ⟨_, live, _, _, _, _, _, length, sp⟩ := iv_state current start.live
  have enough : 16 ≤ (ivDone.regs.get .r14).toNat := by
    rw [length]
    change 16 ≤ current.regs.r14.toNat
    rw [start.length]
    have := sized.1
    omega
  obtain ⟨_, _, _, regs⟩ := mask_count_state ivDone live enough
  have stack : counted.regs.get .rsp = privateStack initial := by
    rw [regs]
    exact sp.trans start.sp
  have selected : counted.regs.get .rcx = BitVec.ofNat 64 (maskInput packet.bytes).bytes.size := by
    rw [regs, Regs.get_set_same, length, mask_input_count]
    change BitVec.ofNat 64 (min (current.regs.r14.toNat - 16) 496) = _
    rw [start.length, Nat.min_comm]
  rw [memory, ← stack, ← selected]
  exact mask_descriptor_words counted

end Discv5.PacketDecode.X86_64
