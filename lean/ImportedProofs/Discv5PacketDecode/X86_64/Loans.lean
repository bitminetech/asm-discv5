import ImportedProofs.Discv5PacketDecode.X86_64.CopySchedule
import ImportedProofs.Discv5PacketDecode.X86_64.LoadBESchedule

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

theorem Entry.privateStack_canonical {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node) :
    canonical (privateStack initial) = true := by
  have inside := caller_region_contains_offset (stackRegion initial) entry.stack_valid 1432 (by change 1432 < 2544; decide)
  have address : (stackRegion initial).base + 1432#64 = privateStack initial := by
    change (initial.regs.rsp - 2544#64) + 1432#64 = initial.regs.rsp - 1112#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact (entry.read _ (.inr (.inr (address ▸ inside)))).1

theorem Entry.called_alignment {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (sp : before.regs.get .rsp = privateStack initial) (target : Val) :
    (CallState before target).regs.rsp.toNat % 16 = 8 := by
  change (before.regs.get .rsp - 8#64).toNat % 16 = 8
  rw [sp, privateStack, BitVec.sub_sub]
  have lower : (1120#64).toNat ≤ initial.regs.rsp.toNat := by
    have := entry.stackLow
    change 1120 ≤ initial.regs.rsp.toNat
    omega
  rw [show (1112#64 + 8#64) = 1120#64 by decide]
  change (initial.regs.rsp - 1120#64).toNat % 16 = 8
  rw [BitVec.toNat_sub_of_le lower]
  have alignment := entry.stackAlign
  simp only [show (1120#64).toNat = 1120 by decide] at lower ⊢
  omega

theorem Entry.continuation_site {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (c : Callee) (atCall : before.rip = c.pc p) :
    p.code.Contains (before.rip + 5#64) ∧ canonical (before.rip + 5#64) = true := by
  have fit : c.site + 5 < extent := by cases c <;> decide
  rw [atCall, Callee.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ⟨caller_region_contains_offset p.code entry.wrapperPlaced _ fit, (entry.code_at fit).1⟩

private def asNative (region : Discv5.Baseline.Region) : Region := ⟨region.base, region.size⟩

theorem Entry.copy_loan_at {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (c : Callee) (target : c.target p = p.copy) (atCall : before.rip = c.pc p)
    (sp : before.regs.get .rsp = privateStack initial) (live : before.ms = none)
    (direction : before.flags.df = false) (images : Images p before)
    (src dst : Region)
    (source : src = ⟨before.regs.rsi, before.regs.rdx.toNat⟩)
    (destination : dst = ⟨before.regs.rdi, before.regs.rdx.toNat⟩)
    (srcValid : src.Valid) (dstValid : dst.Valid)
    (srcHeld : ∀ x, src.Contains x → (p.scope initial packet.size).protected x)
    (dstHeld : ∀ x, dst.Contains x → (p.scope initial packet.size).exclusive x)
    (apart : src.Disjoint dst) (slotApart : (childSlot initial).Disjoint dst) :
    CopyLoan p initial (CallState before (c.target p)) packet.size := by
  let child := CallState before (c.target p)
  have sourceEq : asNative (Discv5.Copy.X86_64.source child) = src := source.symm
  have destinationEq : asNative (Discv5.Copy.X86_64.destination child) = dst := destination.symm
  have slotEq : asNative (Discv5.Copy.X86_64.stack child) = childSlot initial := by
    change (⟨before.regs.get .rsp - 8#64, 8⟩ : Region) = childSlot initial
    rw [← child_slot_base sp]
    rfl
  have link := call_return_slot before (c.target p)
  have resume := entry.continuation_site c atCall
  refine ⟨target, live, direction, entry.called_images images sp _, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, entry.called_alignment sp _, link ▸ resume.2, link ▸ resume.1⟩
  · change (asNative (Discv5.Copy.X86_64.source child)).Valid; rw [sourceEq]; exact srcValid
  · change (asNative (Discv5.Copy.X86_64.destination child)).Valid; rw [destinationEq]; exact dstValid
  · change (asNative (Discv5.Copy.X86_64.stack child)).Valid
    rw [slotEq]
    exact entry.child_slot_valid
  · exact fun x h => srcHeld x (sourceEq ▸ h)
  · exact fun x h => dstHeld x (destinationEq ▸ h)
  · exact fun _ h => entry.child_slot_inside (slotEq ▸ h)
  · exact fun x h k => apart x ⟨sourceEq ▸ h, destinationEq ▸ k⟩
  · exact fun x h k => slotApart x ⟨slotEq ▸ h, destinationEq ▸ k⟩

theorem Entry.load_loan_at {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (atCall : before.rip = Callee.loadSequence.pc p)
    (sp : before.regs.get .rsp = privateStack initial) (live : before.ms = none)
    (direction : before.flags.df = false) (images : Images p before) (count : before.regs.rsi = 8#64)
    (src : Region) (source : src = ⟨before.regs.rdi, 8⟩) (srcValid : src.Valid)
    (srcHeld : ∀ x, src.Contains x → (p.scope initial packet.size).protected x) :
    SequenceLoan p initial (CallState before p.loadBE) packet.size := by
  let child := CallState before p.loadBE
  have sourceEq : asNative (Discv5.LoadBE.X86_64.borrowed child 8) = src := source.symm
  have slotEq : asNative (Discv5.LoadBE.X86_64.returnWord child) = childSlot initial := by
    change (⟨before.regs.get .rsp - 8#64, 8⟩ : Region) = childSlot initial
    rw [← child_slot_base sp]
    rfl
  have link : Discv5.LoadBE.X86_64.continuation child = before.rip + 5#64 :=
    call_return_slot before p.loadBE
  have resume := entry.continuation_site .loadSequence atCall
  have returned : canonical (child.regs.rsp + 8#64) = true := by
    change canonical (before.regs.get .rsp - 8#64 + 8#64) = true
    rw [BitVec.sub_add_cancel, sp]
    exact entry.privateStack_canonical
  have code (i : Nat) (fit : i < 26) : canonical (p.loadBE + BitVec.ofNat 64 i) = true := by
    have inside := caller_region_contains_offset p.loadBECode entry.loadBEPlaced i fit
    exact (entry.read _ (.inl (Program.executable_shared (.inr (.inr (.inl inside)))))).1
  have sourceValid : (Discv5.LoadBE.X86_64.borrowed child 8).Valid := by
    change (asNative (Discv5.LoadBE.X86_64.borrowed child 8)).Valid
    rw [sourceEq]
    exact srcValid
  have stackValid : (Discv5.LoadBE.X86_64.returnWord child).Valid := by
    change (asNative (Discv5.LoadBE.X86_64.returnWord child)).Valid
    rw [slotEq]
    exact entry.child_slot_valid
  exact ⟨rfl, live, direction, entry.called_images images sp _, count, sourceValid,
    stackValid, fun x h => srcHeld x (sourceEq ▸ h),
    fun _ h => entry.child_slot_inside (slotEq ▸ h), entry.called_alignment sp _, returned,
    code 25 (by decide), code 2 (by decide), link ▸ resume.2, link ▸ resume.1⟩

end Discv5.PacketDecode.X86_64
