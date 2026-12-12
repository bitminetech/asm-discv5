import ImportedProofs.Discv5SendWhoareyouX86_64.Layout

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Poly1305.X86_64 (Readable Writable callerStack)
open EthLibPacket.Networking.Discv5 (maskingKey)

set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

structure MaskLayout (original child : Cpu) : Prop where
  stack : child.regs.get .rsp = original.regs.rsp - 64#64
  key : child.regs.get .rdi = original.regs.rsi
  counter : child.regs.get .rsi = original.regs.rsi + 72#64
  input : child.regs.get .rdx = (inputBuffer original).base
  output : child.regs.get .rcx = (maskBuffer original).base

def maskAuthority (base : Val) (s : Cpu) (authority : Authority) : Authority where
  readable p := authority.readable p ∧ (wrapperScope base s 72 72).protected p
  writable p := authority.writable p ∧ (wrapperScope base s 72 72).exclusive p
  executable p := authority.executable p ∧ codeBytes base p

theorem mask_authority_scoped (base : Val) (s : Cpu) (authority : Authority) :
    ScopedAuthority (wrapperScope base s 72 72) (maskAuthority base s authority) := by
  exact ⟨fun _ here => here.2, fun _ here => here.2, fun _ here => .inl (.inr (.inr (.inr (.inl here.2))))⟩

theorem allocation_region {original child : Cpu} (layout : MaskLayout original child) :
    wrapperAllocation child = regionSlice (privateStack original) 0 1432 := by
  unfold wrapperAllocation wrapperStack callerStack regionSlice privateStack
  simp only [layout.stack, BitVec.sub_sub, BitVec.add_zero]
  rfl

private theorem frame_region {original child : Cpu} (layout : MaskLayout original child) :
    wrapperFrameRegion child = regionSlice (privateStack original) 664 768 := by
  unfold wrapperFrameRegion wrapperStack callerStack regionSlice privateStack
  simp only [layout.stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem key_region {original child : Cpu} (layout : MaskLayout original child) :
    expandKeyRegion child = regionSlice (challengeRegion original) 0 16 := by
  unfold expandKeyRegion regionSlice challengeRegion
  simp only [layout.key, BitVec.add_zero]

theorem counter_region {original child : Cpu} (layout : MaskLayout original child) :
    ctrCounterRegion child = regionSlice (challengeRegion original) 72 16 := by
  unfold ctrCounterRegion regionSlice challengeRegion
  rw [layout.counter]

theorem input_region {original child : Cpu} (layout : MaskLayout original child) :
    wrapperInputRegion child 72 = inputBuffer original := by
  unfold wrapperInputRegion inputBuffer regionSlice
  rw [layout.input]
  rfl

theorem output_region {original child : Cpu} (layout : MaskLayout original child) :
    wrapperOutputRegion child 72 = maskBuffer original := by
  unfold wrapperOutputRegion maskBuffer regionSlice
  rw [layout.output]
  rfl

theorem mask_regions {base : Val} {original s : Cpu} {a : Authority}
    (layout : MaskLayout original s)
    (stack : StackLoan original) (scratch : (scratchRegion original).Valid)
    (loan : (challengeRegion original).Valid)
    (stackScratch : (privateStack original).Disjoint (scratchRegion original))
    (stackSlot : (privateStack original).Disjoint (challengeRegion original))
    (stackCode : (privateStack original).Disjoint (literalRegion base))
    (slotScratch : (challengeRegion original).Disjoint (scratchRegion original))
    (scratchCode : (scratchRegion original).Disjoint (literalRegion base))
    (stackRead : ∀ p, (privateStack original).Contains p → Readable a p)
    (stackWrite : ∀ p, (privateStack original).Contains p → Writable a p)
    (scratchRead : ∀ p, (scratchRegion original).Contains p → Readable a p)
    (scratchWrite : ∀ p, (scratchRegion original).Contains p → Writable a p)
    (slotRead : ∀ p, (challengeRegion original).Contains p → Readable a p)
    (literals : (literalRegion base).Valid)
    (literalRead : ∀ p, (literalRegion base).Contains p → Readable a p)
    (offset : s.mem.readSize .q (s.regs.get .rdx + 8#64) = 24#64)
    (count : wrapperInputCount s = 47#64)
    (capacity : wrapperOutputCapacity s = 72#64) :
    WrapperCallRegions base (maskAuthority base s a) s 72 72 := by
  have fixedStack := private_stack_valid stack
  have allocationInside (p : Val) (present : (wrapperAllocation s).Contains p) :
      (privateStack original).Contains p := by
    rw [allocation_region layout] at present
    exact regionSlice_inside _ _ _ fixedStack (by change 0 + 1432 ≤ 1488; decide) p present
  have frameInside (p : Val) (present : (wrapperFrameRegion s).Contains p) :
      (privateStack original).Contains p := by
    rw [frame_region layout] at present
    exact regionSlice_inside _ _ _ fixedStack (by change 664 + 768 ≤ 1488; decide) p present
  have frameAllocation (p : Val) (present : (wrapperFrameRegion s).Contains p) :
      (wrapperAllocation s).Contains p := by
    rw [frame_region layout] at present
    rw [allocation_region layout]
    exact Crypto.HMACSHA256.regionSlice_subset _ _ _ _ _ fixedStack
      (by decide) (by decide) (by change 0 + 1432 ≤ 1488; decide) p present
  have inputInside (p : Val) (present : (wrapperInputRegion s 72).Contains p) :
      (scratchRegion original).Contains p := by
    rw [input_region layout] at present
    exact regionSlice_inside _ _ _ scratch (by change 11016 + 72 ≤ 65536; decide) p present
  have outputInside (p : Val) (present : (wrapperOutputRegion s 72).Contains p) :
      (scratchRegion original).Contains p := by
    rw [output_region layout] at present
    exact regionSlice_inside _ _ _ scratch (by change 11096 + 72 ≤ 65536; decide) p present
  have keyInside (p : Val) (present : (expandKeyRegion s).Contains p) :
      (challengeRegion original).Contains p := by
    rw [key_region layout] at present
    exact regionSlice_inside _ _ _ loan (by change 0 + 16 ≤ 136; decide) p present
  have counterInside (p : Val) (present : (ctrCounterRegion s).Contains p) :
      (challengeRegion original).Contains p := by
    rw [counter_region layout] at present
    exact regionSlice_inside _ _ _ loan (by change 72 + 16 ≤ 136; decide) p present
  have inputValid : (wrapperInputRegion s 72).Valid := by
    rw [input_region layout]
    exact regionSlice_valid _ _ _ scratch (by change 11016 + 72 ≤ 65536; decide)
  have outputValid : (wrapperOutputRegion s 72).Valid := by
    rw [output_region layout]
    exact regionSlice_valid _ _ _ scratch (by change 11096 + 72 ≤ 65536; decide)
  have stackReadAllowed (p : Val) (here : (wrapperAllocation s).Contains p) :
      Readable (maskAuthority base s a) p :=
    let pRights := stackRead p (allocationInside p here)
    ⟨pRights.1, pRights.2, .inr (.inl here)⟩
  have stackWriteAllowed (p : Val) (here : (wrapperAllocation s).Contains p) :
      Writable (maskAuthority base s a) p :=
    let pRights := stackWrite p (allocationInside p here)
    ⟨pRights.1, pRights.2, .inl here⟩
  refine ⟨⟨⟨inputValid, outputValid, ?_, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, stackReadAllowed, stackWriteAllowed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨literals, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [frame_region layout]
    exact regionSlice_valid _ _ _ fixedStack (by change 664 + 768 ≤ 1488; decide)
  · intro p h; exact stackScratch p ⟨frameInside p h.1, inputInside p h.2⟩
  · intro p h; exact stackScratch p ⟨frameInside p h.1, outputInside p h.2⟩
  · intro p h
    obtain ⟨canon, read⟩ := scratchRead p (inputInside p h)
    exact ⟨canon, read, .inl (.inr (.inr (.inl h)))⟩
  · intro p h
    obtain ⟨canon, read⟩ := scratchRead p (outputInside p h)
    exact ⟨canon, read, .inr (.inr h)⟩
  · exact fun p h => stackReadAllowed p (frameAllocation p h)
  · exact fun p h => stackWriteAllowed p (frameAllocation p h)
  · rw [allocation_region layout]
    exact regionSlice_valid _ _ _ fixedStack (by change 0 + 1432 ≤ 1488; decide)
  · rw [key_region layout]
    exact regionSlice_valid _ _ _ loan (by change 0 + 16 ≤ 136; decide)
  · intro p h
    obtain ⟨canon, read⟩ := slotRead p (keyInside p h)
    exact ⟨canon, read, .inl (.inl h)⟩
  · rw [counter_region layout]
    exact regionSlice_valid _ _ _ loan (by change 72 + 16 ≤ 136; decide)
  · intro p h
    obtain ⟨canon, read⟩ := slotRead p (counterInside p h)
    exact ⟨canon, read, .inl (.inr (.inl h))⟩
  · rw [offset, count]; decide
  · rw [capacity]; decide
  · intro p h
    obtain ⟨canon, write⟩ := scratchWrite p (outputInside p h)
    exact ⟨canon, write, .inr h⟩
  · intro p h
    obtain ⟨canon, read⟩ := literalRead p h
    exact ⟨canon, read, .inl (.inr (.inr (.inr (.inr h))))⟩
  · intro p h allowed
    rcases allowed.2 with stk | out
    · exact stackCode p ⟨allocationInside p stk, h⟩
    · exact scratchCode p ⟨outputInside p out, h⟩
  · intro p h; exact stackScratch p ⟨allocationInside p h.1, inputInside p h.2⟩
  · intro p h; exact stackScratch p ⟨allocationInside p h.1, outputInside p h.2⟩
  · intro p h; exact stackSlot p ⟨allocationInside p h.1, keyInside p h.2⟩
  · intro p h; exact stackSlot p ⟨allocationInside p h.1, counterInside p h.2⟩
  · intro p h; exact stackCode p ⟨allocationInside p h.1, h.2⟩
  · rw [input_region layout, output_region layout]; exact (scratch_disjoint original scratch).2.2
  · intro p h; exact slotScratch p ⟨counterInside p h.1, outputInside p h.2⟩
  · intro p h; exact scratchCode p ⟨outputInside p h.1, h.2⟩

theorem mask_code_authority {base : Val} {s : Cpu} {a : Authority}
    (original : CtrCodeAuthority base a) : CtrCodeAuthority base (maskAuthority base s a) := by
  intro routine
  refine ⟨?_, ?_⟩
  · intro byte inside
    obtain ⟨canonicalAddress, executable⟩ := (original routine).code byte inside
    exact ⟨canonicalAddress, executable, ⟨routine, byte, inside, rfl⟩⟩
  · intro p exec write
    exact (original routine).separate p exec.1 write.1

theorem mask_invocation {base : Val} {s : Cpu} {a : Authority} {challenge : Challenge}
    (regions : WrapperCallRegions base (maskAuthority base s a) s 72 72)
    (input : EncodedByteList (byteView s.mem) (s.regs.get .rdx) (headerList challenge))
    (key : ∀ i : Fin 16, s.mem.read (Crypto.ChaCha20.atByte (s.regs.get .rdi) i.val) =
      (maskingKey challenge.peer)[i].toBitVec)
    (counter : ∀ i : Fin 16, s.mem.read (Crypto.ChaCha20.atByte (s.regs.get .rsi) i.val) =
      challenge.iv[i].toBitVec)
    (capacity : wrapperOutputCapacity s = 72#64)
    (pc : s.rip = wrapperPC base 0) (live : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (image : canonicalSpan base (literalsOffset + literals.size))
    (code : CtrCodeLoaded base s) (codeRights : CtrCodeAuthority base a)
    (lit : CtrLiteralsLoaded base s.mem) :
    ∃ call : WrapperInvocation base, call.cpu = s ∧ call.scope = wrapperScope base s 72 72 ∧ MaskInput call challenge := by
  have fits : (headerList challenge).size ≤ 72 := by
    change 72 ≤ 72
    exact Nat.le_refl _
  let call : WrapperInvocation base :=
    ⟨s, maskAuthority base s a, maskingKey challenge.peer, headerList challenge, 72, 72,
      regions, header_layout challenge, fits, input, key, pc, live, link, image, code,
      mask_code_authority codeRights, lit, mask_authority_scoped base s a⟩
  refine ⟨call, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · apply Vector.ext
    intro i hi
    simp only [WrapperInvocation.counter, call, Vector.getElem_ofFn]
    rw [counter ⟨i, hi⟩]
    rfl
  · change (wrapperOutputCapacity s).toNat = 72
    rw [capacity]
    rfl

end Discv5.SendWhoareyou.X86_64
