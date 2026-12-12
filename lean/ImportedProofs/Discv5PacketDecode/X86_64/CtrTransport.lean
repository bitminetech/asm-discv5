import ImportedProofs.Discv5PacketDecode.X86_64.CtrArgs

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline Crypto.AES128CTR.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

attribute [local irreducible] Mem.readSize Mem.writeSize

set_option maxRecDepth 12000

private theorem zero_offset (base : Val) : base + BitVec.ofNat 64 0 = base := BitVec.add_zero base

theorem Entry.ctr_continuation_frame {p : Program} {a : Authority}
    {initial child : Cpu} {m : Mem} {packet : ByteList} {node : NodeId}
    (entry : Entry p a initial packet node) (ptr : CtrPointers initial child)
    (held : ∀ x, (p.scope initial packet.size).protected x → m.read x = child.mem.read x) :
    Discv5.Copy.X86_64.continuation {child with mem := m} =
      Discv5.Copy.X86_64.continuation child := by
  have atSlot : child.regs.get .rsp = (childSlot initial).base :=
    ptr.stack.trans ((BitVec.sub_sub initial.regs.rsp 1112#64 8#64).symm.trans
      (child_slot_base (initial := initial) (before := {initial with regs := initial.regs.set .rsp (privateStack initial)})
        (by rfl)).symm)
  change m.readSize .q (child.regs.get .rsp) = child.mem.readSize .q (child.regs.get .rsp)
  rw [atSlot]
  simpa only [zero_offset] using
    region_word_agrees entry.child_slot_valid (fun x pos => held x (.inr (entry.child_slot_inside pos)))
      0 (by change 0 + 8 ≤ 8; decide)

theorem Entry.ctr_ready_frame {p : Program} {a : Authority}
    {initial child : Cpu} {m : Mem} {packet : ByteList} {node : NodeId} {iv : Block}
    (entry : Entry p a initial packet node) (ready : CtrReady p initial child packet.bytes node iv)
    (held : ∀ x, (p.scope initial packet.size).protected x → m.read x = child.mem.read x) :
    CtrReady p initial {child with mem := m} packet.bytes node iv := by
  refine ⟨⟨ready.ptr.stack, ready.ptr.key, ready.ptr.counter, ready.ptr.input, ready.ptr.output⟩,
    ready.live, ready.pc, entry.images_frame ready.images (fun x h => held x (.inl h)), ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have fit : i.val < (nodeIdRegion initial).bytes :=
      Nat.lt_of_lt_of_le i.isLt (by change 16 ≤ 32; decide)
    have covered : (p.scope initial packet.size).protected
        (Crypto.ChaCha20.atByte (child.regs.get .rdi) i.val) := by
      rw [ready.ptr.key]
      exact .inl (.inr (.inl (caller_region_contains_offset _ entry.nodePlaced i.val fit)))
    exact (held _ covered).trans (ready.key i)
  · intro i
    have fit : i.val < (headerRegion initial).bytes :=
      Nat.lt_of_lt_of_le i.isLt (by change 16 ≤ 1064; decide)
    have covered : (p.scope initial packet.size).protected
        (Crypto.ChaCha20.atByte (child.regs.get .rsi) i.val) := by
      rw [ready.ptr.counter]
      exact .inr (.inl (caller_region_contains_offset _ entry.headerPlaced i.val fit))
    exact (held _ covered).trans (ready.counter i)
  · let input := regionSlice (stackRegion initial) 1432 520
    have fit : 1432 + 520 ≤ (stackRegion initial).bytes := by change 1952 ≤ 2544; decide
    have base : child.regs.get .rdx = input.base :=
      congrArg Region.base ready.ptr.inputRegion
    have bytes := encoded_agree (r := input) (regionSlice_valid _ _ _ entry.stack_valid fit)
      (fun x h => held x (.inr (.inr (regionSlice_inside _ _ _ entry.stack_valid fit x h))))
      0 (mask_input_wf packet.bytes) (by decide : 0 + 520 ≤ 520)
      (by simpa only [zero_offset, ← base] using ready.input)
    simpa only [zero_offset, ← base] using bytes
  · let output := regionSlice (stackRegion initial) 1952 520
    have fit : 1952 + 520 ≤ (stackRegion initial).bytes := by change 2472 ≤ 2544; decide
    have base : child.regs.get .rcx = output.base :=
      congrArg Region.base ready.ptr.outputRegion
    have word := region_word_agrees (r := output) (regionSlice_valid _ _ _ entry.stack_valid fit)
      (fun x h => held x (.inr (.inr (regionSlice_inside _ _ _ entry.stack_valid fit x h))))
      0 (by decide : 0 + 8 ≤ 520)
    exact (by simpa only [zero_offset, ← base] using word :
      wrapperOutputCapacity {child with mem := m} = wrapperOutputCapacity child).trans ready.capacity
  · change canonical (Discv5.Copy.X86_64.continuation {child with mem := m}) = true
    rw [entry.ctr_continuation_frame ready.ptr held]
    exact ready.returnCanonical

end Discv5.PacketDecode.X86_64
