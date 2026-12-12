import ImportedProofs.Discv5SendWhoareyouX86_64.HeaderStage

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Poly1305.X86_64 (Readable Writable)
open EthLibPacket.Networking.Discv5 (maskingKey)

theorem Entry.mask_ready {p : Program} {a : Authority} {actual : Nat} {s before : Cpu} {m : Mem}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (live : before.ms = none)
    (layout : MaskLayout s ({called before p.ctr with mem := m}))
    (images : Images p ({called before p.ctr with mem := m}))
    (input : EncodedByteList (byteView ({called before p.ctr with mem := m}).mem) (inputBuffer s).base
      (headerList challenge))
    (sameSlot : ∀ x, (challengeRegion s).Contains x → ({called before p.ctr with mem := m}).mem.read x = s.mem.read x)
    (capacity : wrapperOutputCapacity ({called before p.ctr with mem := m}) = 72#64)
    (link : m.readSize .q (before.regs.rsp - 8#64) = Callee.ctr.resume p.base) :
    ∃ child : WrapperInvocation p.ctr, child.cpu = {called before p.ctr with mem := m} ∧
      child.scope = wrapperScope p.ctr ({called before p.ctr with mem := m}) 72 72 ∧ MaskInput child challenge := by
  have stackCode : (privateStack s).Disjoint (literalRegion p.ctr) :=
    fun q hit => entry.noAlias q (.inr (.inr (.inr (.inl hit.2)))) (.inl hit.1)
  have scratchCode : (scratchRegion s).Disjoint (literalRegion p.ctr) :=
    fun q hit => entry.noAlias q (.inr (.inr (.inr (.inl hit.2)))) (.inr (.inl hit.1))
  have stackRead (q) (hit : (privateStack s).Contains q) : Readable a q :=
    entry.readable q (.inr (.inl hit))
  have stackWrite (q) (hit : (privateStack s).Contains q) : Writable a q :=
    entry.writable q (.inl hit)
  have scratchRead (q) (hit : (scratchRegion s).Contains q) : Readable a q :=
    entry.readable q (.inr (.inr (.inl hit)))
  have scratchWrite (q) (hit : (scratchRegion s).Contains q) : Writable a q :=
    entry.writable q (.inr (.inl hit))
  have slotRead (q) (hit : (challengeRegion s).Contains q) : Readable a q :=
    entry.readable q (.inl (.inr (.inr (.inr (.inr (.inr (.inl hit)))))))
  have literalRead (q) (hit : (literalRegion p.ctr).Contains q) : Readable a q :=
    entry.readable q (.inl (.inr (.inr (.inr (.inl hit)))))
  rw [← layout.input] at input
  have offset : ({called before p.ctr with mem := m}).mem.readSize .q
      (({called before p.ctr with mem := m}).regs.get .rdx + 8#64) = 24#64 := by
    simpa only [← byteView_read64] using input.offset
  have count : wrapperInputCount ({called before p.ctr with mem := m}) = 47#64 := by
    simpa only [wrapperInputCount, ← byteView_read64, header_count] using input.count
  have regions := mask_regions layout entry.stack entry.scratch entry.challenge.valid entry.stackScratch
    entry.stackSlot stackCode entry.slotScratch scratchCode stackRead stackWrite scratchRead scratchWrite
    slotRead entry.literalValid literalRead offset count capacity
  have returnCanonical : canonical (m.readSize .q (before.regs.rsp - 8#64)) = true := by
    rw [link]
    exact entry.code _ (.inl (entry.callsite_bytes .ctr))
  apply mask_invocation regions input ?_ ?_ capacity ?_ live returnCanonical entry.maskCode images.mask
    entry.ctrAuthority images.literals
  · intro i
    rw [layout.key]
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset (challengeRegion s)
      entry.challenge.valid i.val (by change i.val < 136; have h := i.isLt; omega)
    simp only [challengeRegion] at hit
    rw [Crypto.ChaCha20.atByte, sameSlot _ hit]
    exact entry.challenge.key i
  · intro i
    rw [layout.counter]
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset (challengeRegion s)
      entry.challenge.valid (72 + i.val) (by change 72 + i.val < 136; have h := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at hit
    simp only [challengeRegion] at hit
    rw [Crypto.ChaCha20.atByte, sameSlot _ hit]
    exact entry.challenge.iv i
  · change p.ctr = _
    simp [wrapperPC, ctrOffset]

end Discv5.SendWhoareyou.X86_64
