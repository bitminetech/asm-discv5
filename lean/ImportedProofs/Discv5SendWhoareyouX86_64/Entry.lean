import ImportedProofs.Discv5SendWhoareyouX86_64.SendPlan

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (Readable Writable)

structure Program where
  base : Val
  copy : Val
  ctr : Val
  send : Val
  words : CallWords

def Program.scope (p : Program) (s : Cpu) (capacity : Nat) : BorrowScope :=
  borrow s p.base p.copy p.ctr p.send capacity

structure Images (p : Program) (s : Cpu) : Prop where
  caller : ExactLoaded p.base p.words s.mem
  copy : Discv5.Copy.X86_64.ImageLoaded p.copy s.mem
  mask : CtrCodeLoaded p.ctr s
  literals : CtrLiteralsLoaded p.ctr s.mem
  packet : SendNative.Loaded s p.send

structure Entry (program : Program) (a : Authority) (actual : Nat) (s : Cpu) (challenge : Challenge) : Prop where
  pc : s.rip = program.base
  running : s.ms = none
  forward : s.flags.df = false
  relocations : Relocations program.base program.copy program.ctr program.send program.words
  images : Images program s
  ownCode : (⟨program.base, extent⟩ : Region).Valid
  copyCode : (⟨program.copy, 9⟩ : Region).Valid
  maskCode : canonicalSpan program.ctr (literalsOffset + literals.size)
  literalValid : (literalRegion program.ctr).Valid
  sendCode : ∀ r ∈ SendNative.codeRegions program.send, r.Valid
  sendBelow : 6592 ≤ program.send.toNat
  ctrAuthority : CtrCodeAuthority program.ctr a
  stack : StackLoan s
  challenge : ChallengeLoan s challenge
  scratch : (scratchRegion s).Valid
  queue : SendNative.QueueLoan s actual
  noAlias : ∀ p, (program.scope s actual).shared p → ¬(program.scope s actual).exclusive p
  stackScratch : (privateStack s).Disjoint (scratchRegion s)
  stackQueue : (privateStack s).Disjoint (SendNative.queueRegion s actual)
  scratchQueue : (scratchRegion s).Disjoint (SendNative.queueRegion s actual)
  code : ∀ p, (program.scope s actual).shared p → canonical p = true
  readable : ∀ p, (program.scope s actual).protected p → Readable a p
  writable : ∀ p, (program.scope s actual).exclusive p → Writable a p
  callerExecutable : ∀ p, (⟨program.base, extent⟩ : Region).Contains p → a.executable p
  copyExecutable : ∀ p, (⟨program.copy, 9⟩ : Region).Contains p → a.executable p
  packetExecutable : ∀ r ∈ SendNative.codeRegions program.send, ∀ p, r.Contains p → a.executable p
  liveReturn : canonical (s.mem.readSize .q s.regs.rsp) = true ∧ a.executable (s.mem.readSize .q s.regs.rsp)
  returnOutside : ¬(program.scope s actual).shared (s.mem.readSize .q s.regs.rsp) ∧
    ¬(program.scope s actual).exclusive (s.mem.readSize .q s.regs.rsp)
  resumeCanonical : canonical (s.regs.rsp + 8#64) = true
  childReturnOutside : ∀ c : Callee, ¬(⟨c.destination program.copy program.ctr program.send,
    match c with | .ctr => literalsOffset + literals.size | .sendPacket => 110 | _ => 9⟩ : Region).Contains
      (c.resume program.base)
  sendReturnOutside : ∀ r ∈ SendNative.codeRegions program.send,
    ¬ r.Contains (Callee.sendPacket.resume program.base)

theorem Entry.stackSlot {p : Program} {a : Authority} {actual : Nat} {s : Cpu} {challenge : Challenge}
    (entry : Entry p a actual s challenge) : (privateStack s).Disjoint (challengeRegion s) := by
  intro x hit
  exact entry.noAlias x (.inr (.inr (.inr (.inr (.inr (.inl hit.2)))))) (.inl hit.1)

theorem Entry.slotScratch {p : Program} {a : Authority} {actual : Nat} {s : Cpu} {challenge : Challenge}
    (entry : Entry p a actual s challenge) : (challengeRegion s).Disjoint (scratchRegion s) := by
  intro x hit
  exact entry.noAlias x (.inr (.inr (.inr (.inr (.inr (.inl hit.1)))))) (.inr (.inl hit.2))

theorem Entry.callsite_bytes {p : Program} {a : Authority} {actual : Nat} {s : Cpu} {challenge : Challenge}
    (entry : Entry p a actual s challenge) (call : Callee) :
    (⟨p.base, extent⟩ : Region).Contains (call.resume p.base) := by
  unfold Callee.resume
  apply caller_region_contains_offset _ entry.ownCode
  change call.site + 5 < extent
  cases call <;> decide +kernel

theorem Entry.codeImmutable {p : Program} {a : Authority} {actual : Nat} {s : Cpu} {challenge : Challenge}
    (entry : Entry p a actual s challenge) :
    ∀ i < extent, ¬(p.scope s actual).exclusive (p.base + BitVec.ofNat 64 i) :=
  fun i inside => entry.noAlias _ (caller_code entry.ownCode i inside)

theorem Entry.targetCanonical {p : Program} {a : Authority} {actual : Nat} {s : Cpu} {challenge : Challenge}
    (entry : Entry p a actual s challenge) (call : Callee) :
    canonical (call.destination p.copy p.ctr p.send) = true := by
  have copy : canonical p.copy = true := by
    apply entry.code
    exact .inr (.inl (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_contains_offset (⟨p.copy, 9⟩ : Region) entry.copyCode 0 (by change 0 < 9; decide)))
  rcases call with _ | _ | _ | _ | _
  · exact copy
  · simpa only [BitVec.add_zero] using entry.maskCode 0 (by decide +kernel)
  · exact copy
  · exact copy
  · have valid := entry.sendCode ⟨p.send, 110⟩ (by simp [SendNative.codeRegions])
    apply entry.code
    refine .inr (.inr (.inr (.inr (.inl ⟨⟨p.send, 110⟩, ?_, ?_⟩))))
    · simp [SendNative.codeRegions]
    · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        caller_region_contains_offset (⟨p.send, 110⟩ : Region) valid 0 (by change 0 < 110; decide)

theorem Entry.child_code {p : Program} {a : Authority} {actual : Nat} {s : Cpu} {challenge : Challenge}
    (entry : Entry p a actual s challenge) :
    SendPlan.Code (p.scope s actual) p.send := by
  have address : ∀ r ∈ SendNative.codeRegions p.send, ∀ i < r.size,
      (p.scope s actual).shared (r.base + BitVec.ofNat 64 i) := by
    intro r present i inside
    have valid := entry.sendCode r present
    have byte := caller_region_contains_offset (⟨r.base, r.size⟩ : Region) valid i inside
    exact .inr (.inr (.inr (.inr (.inl ⟨r, present, byte⟩))))
  have available : ∀ r ∈ SendNative.codeRegions p.send, SendPath.CodeBorrow (p.scope s actual) r.base r.size := by
    intro r present i inside
    have shared := address r present i inside
    exact ⟨.inl shared, entry.noAlias _ shared⟩
  exact ⟨available ⟨p.send, 110⟩ (by simp [SendNative.codeRegions]),
    available ⟨Discv5.SendPacket.X86_64.actionPC p.send, 100⟩ (by simp [SendNative.codeRegions]),
    available ⟨Discv5.SendPacket.X86_64.copyPC p.send, 9⟩ (by simp [SendNative.codeRegions]),
    available ⟨Discv5.SendPacket.X86_64.zeroPC p.send, 11⟩ (by simp [SendNative.codeRegions])⟩

theorem Entry.images_of_frame {p : Program} {a : Authority} {actual : Nat} {s current next : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (loaded : Images p current)
    (frame : ∀ x, (p.scope s actual).shared x → next.mem.read x = current.mem.read x) :
    Images p next := by
  have reads {base : Val} {count : Nat}
      (covered : ∀ i < count, (p.scope s actual).shared (base + BitVec.ofNat 64 i)) :
      (List.range count).map (fun i => UInt8.ofBitVec (next.mem.read (base + BitVec.ofNat 64 i))) =
      (List.range count).map (fun i => UInt8.ofBitVec (current.mem.read (base + BitVec.ofNat 64 i))) := by
    apply List.map_congr_left
    intro i inside
    rw [frame _ (covered i (List.mem_range.mp inside))]
  have sendBytes (r : Discv5.Baseline.Region) (member : r ∈ SendNative.codeRegions p.send) :
      ∀ i < r.size, (p.scope s actual).shared (r.base + BitVec.ofNat 64 i) := by
    intro i inside
    have valid := entry.sendCode r member
    have byte := caller_region_contains_offset (⟨r.base, r.size⟩ : Region) valid i inside
    exact .inr (.inr (.inr (.inr (.inl ⟨r, member, byte⟩))))
  refine ⟨?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i h
    rw [frame _ (caller_code entry.ownCode i h)]
    exact loaded.caller i h
  · have same := reads (base := p.copy) (count := 9) (fun i inside =>
      .inr (.inl (caller_region_contains_offset (⟨p.copy, 9⟩ : Region) entry.copyCode i inside)))
    exact same.trans loaded.copy
  · intro r i h
    have bytes : next.mem.read (r.address p.ctr + BitVec.ofNat 64 i) =
        current.mem.read (r.address p.ctr + BitVec.ofNat 64 i) :=
      frame _ (.inr (.inr (.inl ⟨r, i, h, rfl⟩)))
    exact (congrArg UInt8.ofBitVec bytes).trans (loaded.mask r i h)
  · intro i
    rw [frame _ (.inr (.inr (.inr (.inl (caller_region_contains_offset _ entry.literalValid _ i.isLt)))))]
    exact loaded.literals i
  · exact (reads (sendBytes ⟨p.send, 110⟩ (by simp [SendNative.codeRegions]))).trans loaded.packet.wrapper
  · exact (reads (sendBytes ⟨Discv5.SendPacket.X86_64.actionPC p.send, 100⟩
      (by simp [SendNative.codeRegions]))).trans loaded.packet.action
  · exact (reads (sendBytes ⟨Discv5.SendPacket.X86_64.zeroPC p.send, 11⟩
      (by simp [SendNative.codeRegions]))).trans loaded.packet.zero
  · exact (reads (sendBytes ⟨Discv5.SendPacket.X86_64.copyPC p.send, 9⟩
      (by simp [SendNative.codeRegions]))).trans loaded.packet.copy

theorem Entry.call_ready {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge) (images : Images p current)
    (call : Callee) (live : current.ms = none)
    (pc : current.rip = p.base + BitVec.ofNat 64 call.site) :
    CallEntry call p.base p.copy p.ctr p.send p.words current :=
  ⟨live, pc, entry.targetCanonical call, entry.relocations, images.caller⟩

end Discv5.SendWhoareyou.X86_64
