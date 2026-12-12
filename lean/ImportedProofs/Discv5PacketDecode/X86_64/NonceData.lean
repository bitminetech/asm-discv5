import ImportedProofs.Discv5PacketDecode.X86_64.PlainCopy
import Reference.Discv5PacketDecodeAuth

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (read64_write64)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

attribute [local irreducible] Mem.writeSize

attribute [local irreducible] Mem.readSize in
theorem word_slice_frame {m : Mem} {r : Region} (valid : r.Valid) (offset : Nat)
    (fit : offset + 8 ≤ r.bytes) (value x : Val)
    (outside : ¬(regionSlice r offset 8).Contains x) :
    (m.writeSize .q (r.base + BitVec.ofNat 64 offset) value).read x = m.read x := by
  have sliceValid := regionSlice_valid r offset 8 valid fit
  have saved := write_word_outside (m := m) (r := regionSlice r offset 8) sliceValid 0 (by change 0 + 8 ≤ 8; decide) value x outside
  have base : (regionSlice r offset 8).base + BitVec.ofNat 64 0 = r.base + BitVec.ofNat 64 offset :=
    BitVec.add_zero _
  rwa [base] at saved

theorem Entry.saved_flag_frame {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (sp : s.regs.get .rsp = privateStack initial) (header : s.regs.get .r12 = initial.regs.get .rdx)
    (x : Val) (noStack : ¬(regionSlice (stackRegion initial) 2472 8).Contains x)
    (noHeader : ¬(headerSlice initial 32 8).Contains x) :
    (savedFlag s).read x = s.mem.read x := by
  rw [savedFlag, sp, privateStack_base initial 1040, header]
  exact (word_slice_frame entry.headerPlaced 32 (by change 32 + 8 ≤ 1064; decide) _ x noHeader).trans
    (word_slice_frame entry.stack_valid 2472 (by change 2472 + 8 ≤ 2544; decide) _ x noStack)

theorem Entry.saved_flag_clear {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : ClearPrefix p initial s packet node iv) :
    Bytes (savedFlag s) (plaintextBase initial) (clearBytes packet node iv) := by
  intro i fit
  have cap : (clearBytes packet node iv).length ≤ 496 := by
    rw [clear_bytes_length]
    exact Nat.min_le_left _ _
  let x := plaintextBase initial + BitVec.ofNat 64 i
  let clear := clearSlice initial 0 496
  have clearBase : clear.base = plaintextBase initial :=
    (clear_slice_base initial 0 496).trans (BitVec.add_zero _)
  have valid : clear.Valid := regionSlice_valid _ _ _ entry.stack_valid (by change 1976 + 496 ≤ 2544; decide)
  have inside : clear.Contains x := by
    rw [show x = clear.base + BitVec.ofNat 64 i from congrArg (· + BitVec.ofNat 64 i) clearBase.symm]
    exact caller_region_contains_offset clear valid i (by change i < 496; omega)
  have noStack : ¬(regionSlice (stackRegion initial) 2472 8).Contains x := fun hit =>
    regionSlices_disjoint (stackRegion initial) 1976 496 2472 8 entry.stack_valid
      (by decide) (by change 2472 + 8 ≤ 2544; decide) x ⟨inside, hit⟩
  have noHeader : ¬(headerSlice initial 32 8).Contains x := fun hit =>
    entry.stackHeader x ⟨regionSlice_inside _ _ _ entry.stack_valid
      (by change 1976 + 496 ≤ 2544; decide) x inside,
      regionSlice_inside _ _ _ entry.headerPlaced (by change 32 + 8 ≤ 1064; decide) x hit⟩
  exact (entry.saved_flag_frame ready.stack ready.header x noStack noHeader).trans (ready.plaintext i fit)

theorem nonce_bytes_length (packet : ByteList) (node : NodeId) (iv : Block) (size : WellSized packet) :
    (((clearBytes packet node iv).drop 9).take 12).length = 12 := by
  rw [List.length_take, List.length_drop, clear_bytes_length, Nat.min_eq_left]
  have floor := size.1
  omega


def clearFlag (packet : ByteList) (node : NodeId) (iv : Block) : UInt8 :=
  ((clearBytes packet node iv)[8]?).getD 0

theorem clear_flag_present (packet : ByteList) (node : NodeId) (iv : Block) (size : WellSized packet) :
    (clearBytes packet node iv)[8]? = some (clearFlag packet node iv) := by
  have available : 8 < (clearBytes packet node iv).length := by
    rw [clear_bytes_length]
    have floor := size.1
    omega
  simp only [clearFlag, getElem?_pos (clearBytes packet node iv) 8 available, Option.getD_some]

theorem ClearPrefix.flag_value {p : Program} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (ready : ClearPrefix p initial s packet node iv) (size : WellSized packet) :
    flagValue s = (clearFlag packet node iv).toBitVec.zeroExtend 64 := by
  have available : 8 < (clearBytes packet node iv).length := by
    rw [clear_bytes_length]
    have floor := size.1
    omega
  have byte : s.mem.read (plaintextBase initial + 8#64) = (clearFlag packet node iv).toBitVec := by
    simpa only [clearFlag, getElem?_pos (clearBytes packet node iv) 8 available, Option.getD_some] using
      ready.plaintext 8 available
  unfold flagValue
  rw [ready.source]
  have read (m : Mem) (x : Val) : m.readSize .b x = (m.read x).setWidth 64 := by
    unfold Mem.readSize
    change ((0#64 <<< 8) ||| (m.read x).setWidth 64) = _
    simp
  rw [read, byte]
  apply BitVec.eq_of_getLsbD_eq
  intro i hit
  change (Value.trunc .b _).getLsbD i = _
  by_cases fits : i < 8
  · rw [Value.trunc_getLsbD_low _ _ _ fits]
  · rw [Value.trunc_getLsbD_high _ _ _ (Nat.le_of_not_lt fits)]
    simp only [BitVec.zeroExtend, BitVec.getLsbD_setWidth, hit, decide_true, Bool.true_and]
    exact (BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt fits)).symm

structure FlagWords (initial : Cpu) (m : Mem) (flag : UInt8) : Prop where
  stack : m.readSize .q (privateStack initial + 1040#64) = flag.toBitVec.zeroExtend 64
  header : m.readSize .q (initial.regs.rdx + 32#64) = flag.toBitVec.zeroExtend 64

theorem Entry.saved_flag_words {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (ready : ClearPrefix p initial s packet node iv) (size : WellSized packet) :
    FlagWords initial (savedFlag s) (clearFlag packet node iv) := by
  let b := privateStack initial + 1040#64
  let h := initial.regs.rdx + 32#64
  let w := flagValue s
  have written : savedFlag s = (s.mem.writeSize .q b w).writeSize .q h w := by
    unfold savedFlag
    rw [ready.stack, ready.header]
    rfl
  have value := ready.flag_value size
  constructor
  · rw [written]
    calc
      ((s.mem.writeSize .q b w).writeSize .q h w).readSize .q b = (s.mem.writeSize .q b w).readSize .q b := by
        apply read_word_congr
        intro i fit
        have stackAddr : (stackRegion initial).Contains (b + BitVec.ofNat 64 i) := by
          dsimp only [b]
          rw [privateStack_base initial 1040, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact caller_region_contains_offset _ entry.stack_valid _
            (by change 2472 + i < 2544; omega)
        exact word_slice_frame entry.headerPlaced 32 (by change 32 + 8 ≤ 1064; decide) w _
          (fun hit => entry.stackHeader _ ⟨stackAddr,
            regionSlice_inside _ _ _ entry.headerPlaced (by change 32 + 8 ≤ 1064; decide) _ hit⟩)
      _ = w := read64_write64 _ _ _
      _ = _ := value
  · rw [written]
    exact (read64_write64 _ _ _).trans value


theorem Entry.flag_words_frame {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} {before after : Mem} {flag : UInt8} (entry : Entry p a initial packet node)
    (words : FlagWords initial before flag)
    (stack : ∀ x, (regionSlice (stackRegion initial) 2472 8).Contains x → after.read x = before.read x)
    (header : ∀ x, (headerSlice initial 32 8).Contains x → after.read x = before.read x) :
    FlagWords initial after flag := by
  constructor
  · rw [privateStack_base initial 1040]
    refine (read_word_congr before after _ ?_).trans ?_
    · intro i fit
      apply stack
      exact caller_region_contains_offset (regionSlice (stackRegion initial) 2472 8)
        (regionSlice_valid _ _ _ entry.stack_valid (by change 2472 + 8 ≤ 2544; decide)) i fit
    · simpa only [← privateStack_base initial 1040] using words.stack
  · refine (read_word_congr before after _ ?_).trans words.header
    intro i fit
    apply header
    exact caller_region_contains_offset (headerSlice initial 32 8)
      (regionSlice_valid _ _ _ entry.headerPlaced (by change 32 + 8 ≤ 1064; decide)) i fit

theorem Entry.flag_words_copy_frame {p : Program} {a : Authority} {initial before out : Cpu}
    {packet : ByteList} {node : NodeId} {flag : UInt8} {bytes : List UInt8}
    (entry : Entry p a initial packet node)
    (result : HeaderCopyResult p initial before out .copyNonce 16 bytes)
    (count : bytes.length = 12) (words : FlagWords initial before.mem flag) :
    FlagWords initial out.mem flag := by
  have stackFits : 2472 + 8 ≤ (stackRegion initial).bytes := by change 2480 ≤ 2544; decide
  have nonceFits : 16 + bytes.length ≤ (headerRegion initial).bytes := by
    change 16 + bytes.length ≤ 1064
    rw [count]
    decide
  have flagFits : 32 + 8 ≤ (headerRegion initial).bytes := by change 40 ≤ 1064; decide
  apply entry.flag_words_frame words
  · intro x flagSlot
    apply result.frame
    · intro dst
      exact entry.stackHeader x ⟨regionSlice_inside _ _ _ entry.stack_valid stackFits x flagSlot,
        regionSlice_inside _ _ _ entry.headerPlaced nonceFits x dst⟩
    · exact fun hit => regionSlices_disjoint _ 1424 8 2472 8 entry.stack_valid (by decide) stackFits x ⟨hit, flagSlot⟩
  · intro x flagSlot
    apply result.frame
    · exact fun hit => regionSlices_disjoint _ 16 bytes.length 32 8 entry.headerPlaced
        (by rw [count]; decide) flagFits x ⟨hit, flagSlot⟩
    · intro child
      exact entry.stackHeader x ⟨regionSlice_inside _ _ _ entry.stack_valid (by change 1424 + 8 ≤ 2544; decide) x child,
        regionSlice_inside _ _ _ entry.headerPlaced flagFits x flagSlot⟩

theorem Entry.flag_words_borrowed {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} {before after : Mem} {flag : UInt8} (entry : Entry p a initial packet node)
    (words : FlagWords initial before flag)
    (held : KeepsBorrowed (p.scope initial packet.size) before.read after.read) :
    FlagWords initial after flag :=
  entry.flag_words_frame words
    (fun x h => held x (.inr (.inr (regionSlice_inside _ _ _ entry.stack_valid
      (by change 2472 + 8 ≤ 2544; decide) x h))))
    (fun x h => held x (.inr (.inl (regionSlice_inside _ _ _ entry.headerPlaced
      (by change 32 + 8 ≤ 1064; decide) x h))))

end Discv5.PacketDecode.X86_64
