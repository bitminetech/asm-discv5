import ImportedProofs.Discv5PacketDecode.X86_64.AssociatedArgs

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

structure AssociatedWords (m : Mem) (header count : Val) : Prop where
  capacity : wordAt m header 528 = 536#64
  offset : wordAt m header 536 = 24#64
  length : wordAt m header 544 = count

theorem associated_descriptors (s : Cpu) :
    AssociatedWords (associatedWords s) (s.regs.get .r12) (s.regs.get .rax + 39#64) := by
  constructor <;> unfold associatedWords <;>
    simp (disch := decide) only [wordAt_putAt_other, wordAt_putAt_same] <;> rfl

theorem Entry.associated_words_frame {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (base : s.regs.get .r12 = initial.regs.get .rdx)
    (x : Val) (held : ¬(headerSlice initial 528 24).Contains x) :
    (associatedWords s).read x = s.mem.read x := by
  have valid : (headerSlice initial 528 24).Valid :=
    regionSlice_valid _ _ _ entry.headerPlaced (by change 552 ≤ 1064; decide)
  have outside (off : Nat) (fit : 528 ≤ off ∧ off + 8 ≤ 552) :
      ¬(headerSlice initial off 8).Contains x := by
    intro h
    apply held
    have nested : headerSlice initial off 8 = regionSlice (headerSlice initial 528 24) (off - 528) 8 := by
      unfold headerSlice
      change Region.mk ((headerRegion initial).base + BitVec.ofNat 64 off) 8 =
        Region.mk ((headerRegion initial).base + BitVec.ofNat 64 528 + BitVec.ofNat 64 (off - 528)) 8
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 528 + (off - 528) = off by omega]
    exact regionSlice_inside _ _ _ valid (by change off - 528 + 8 ≤ 24; omega) x (nested ▸ h)

  unfold associatedWords putAt
  rw [base]
  exact (word_slice_frame entry.headerPlaced 536 (by change 544 ≤ 1064; decide) _ x
    (outside 536 (by decide))).trans ((word_slice_frame entry.headerPlaced 528
      (by change 536 ≤ 1064; decide) _ x (outside 528 (by decide))).trans
      (word_slice_frame entry.headerPlaced 544 (by change 552 ≤ 1064; decide) _ x (outside 544 (by decide))))

theorem Entry.associated_iv_copy {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (entry : Entry p a initial packet node)
    (pc : before.rip = Callee.copyIv.pc p) (sp : before.regs.get .rsp = privateStack initial)
    (live : before.ms = none) (direction : before.flags.df = false) (images : Images p before)
    (source : before.regs.rsi = initial.regs.rdx)
    (destination : before.regs.rdi = initial.regs.rdx + 552#64)
    (count : before.regs.rdx = 16#64) (bytes : Bytes before.mem initial.regs.rdx iv.toList) :
    CopyLoan p initial (CallState before p.copy) packet.size ∧
    ∃ out events, Discv5.Copy.X86_64.Completed (CallState before p.copy) out events ∧
      events.length = 20 ∧ HeaderCopyResult p initial before out .copyIv 552 iv.toList := by
  let src := headerSlice initial 0 16
  let dst := headerSlice initial 552 16
  have srcBase : src.base = initial.regs.rdx := BitVec.add_zero _
  have srcFit : 0 + 16 ≤ (headerRegion initial).bytes := by change 16 ≤ 1064; decide
  have dstFit : 552 + 16 ≤ (headerRegion initial).bytes := by change 568 ≤ 1064; decide
  have srcValid := regionSlice_valid _ _ _ entry.headerPlaced srcFit
  have dstValid := regionSlice_valid _ _ _ entry.headerPlaced dstFit
  have countNat : before.regs.rdx.toNat = 16 := by rw [count]; rfl
  have srcHeader (x) (h : src.Contains x) : (headerRegion initial).Contains x :=
    regionSlice_inside _ _ _ entry.headerPlaced srcFit x h
  have dstHeader (x) (h : dst.Contains x) : (headerRegion initial).Contains x :=
    regionSlice_inside _ _ _ entry.headerPlaced dstFit x h
  have slotHeader (r : Region) (included : ∀ x, r.Contains x → (headerRegion initial).Contains x) :
      (childSlot initial).Disjoint r := fun x both => entry.stackHeader x
    ⟨regionSlice_inside _ _ _ entry.stack_valid (by change 1432 ≤ 2544; decide) x both.1, included x both.2⟩
  have loan := entry.copy_loan_at .copyIv rfl pc sp live direction images src dst
    (congrArg₂ Region.mk (srcBase.trans source.symm) countNat.symm)
    (congrArg₂ Region.mk destination.symm countNat.symm) srcValid dstValid
    (fun x h => .inr (.inl (srcHeader x h))) (fun x h => .inl (dstHeader x h))
    (regionSlices_disjoint _ 0 16 552 16 entry.headerPlaced (by decide) dstFit)
    (slotHeader dst dstHeader)
  have length : iv.toList.length = 16 := Vector.length_toList
  obtain ⟨out, events, ran, steps, result⟩ := entry.header_copy_data .copyIv pc sp loan
    (by rw [length]; exact dstFit) (source.trans srcBase.symm) srcValid length.symm
    (slotHeader src srcHeader) destination (countNat.trans length.symm)
    (by simpa only [srcBase] using bytes)
  exact ⟨loan, out, events, ran, by rw [steps, length], result⟩

end Discv5.PacketDecode.X86_64
