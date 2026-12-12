import ImportedProofs.Discv5PacketDecode.X86_64.NoncePath

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open EthLibPacket.Networking.Discv5 (NodeId)

def clearSlice (s : Cpu) (offset count : Nat) : Region :=
  regionSlice (stackRegion s) (1976 + offset) count

def headerSlice (s : Cpu) (offset count : Nat) : Region :=
  regionSlice (headerRegion s) offset count

theorem clear_slice_base (s : Cpu) (offset count : Nat) :
    (clearSlice s offset count).base = plaintextBase s + BitVec.ofNat 64 offset := by
  change _ = (privateStack s + BitVec.ofNat 64 544) + BitVec.ofNat 64 offset
  rw [privateStack_base, BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

theorem Entry.plain_copy_loan {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node)
    (c : Callee) (target : c.target p = p.copy) (pc : before.rip = c.pc p)
    (sp : before.regs.get .rsp = privateStack initial) (live : before.ms = none)
    (forward : before.flags.df = false) (images : Images p before)
    {src dst n : Nat} (sourceFits : src + n ≤ 496) (destinationFits : dst + n ≤ 1064)
    (source : before.regs.rsi = plaintextBase initial + BitVec.ofNat 64 src)
    (destination : before.regs.rdi = initial.regs.rdx + BitVec.ofNat 64 dst)
    (count : before.regs.rdx.toNat = n) :
    CopyLoan p initial (CallState before (c.target p)) packet.size := by
  let sourceReg := clearSlice initial src n
  let targetReg := headerSlice initial dst n
  have fitsStack : (1976 + src) + n ≤ (stackRegion initial).bytes := by
    change (1976 + src) + n ≤ 2544
    omega
  have fitsHeader : dst + n ≤ (headerRegion initial).bytes := destinationFits
  have srcIn (x : Val) (h : sourceReg.Contains x) : (stackRegion initial).Contains x :=
    regionSlice_inside _ _ _ entry.stack_valid fitsStack x h
  have dstIn (x : Val) (h : targetReg.Contains x) : (headerRegion initial).Contains x :=
    regionSlice_inside _ _ _ entry.headerPlaced fitsHeader x h
  apply entry.copy_loan_at c target pc sp live forward images sourceReg targetReg
  · exact congrArg₂ Region.mk ((clear_slice_base initial src n).trans source.symm) count.symm
  · exact congrArg₂ Region.mk destination.symm count.symm
  · exact regionSlice_valid _ _ _ entry.stack_valid fitsStack
  · exact regionSlice_valid _ _ _ entry.headerPlaced fitsHeader
  · exact fun x h => .inr (.inr (srcIn x h))
  · exact fun x h => .inl (dstIn x h)
  · exact fun x h => entry.stackHeader x ⟨srcIn x h.1, dstIn x h.2⟩
  · exact fun x h => entry.stackHeader x ⟨regionSlice_inside _ _ _ entry.stack_valid
      (by decide : 1424 + 8 ≤ 2544) x h.1, dstIn x h.2⟩

theorem Entry.plain_copy_source_frame {p : Program} {a : Authority} {initial before : Cpu}
    {packet : ByteList} {node : NodeId} {target x : Val} {off count : Nat}
    (entry : Entry p a initial packet node) (sp : before.regs.get .rsp = privateStack initial)
    (fit : off + count ≤ 496) (inside : (clearSlice initial off count).Contains x) :
    (CallState before target).mem.read x = before.mem.read x := by
  have fits : (1976 + off) + count ≤ (stackRegion initial).bytes := by
    change (1976 + off) + count ≤ 2544
    omega
  apply call_write_frame sp entry.child_slot_valid
  exact fun h => regionSlices_disjoint _ 1424 8 (1976 + off) count entry.stack_valid
    (by omega) fits x ⟨h, inside⟩


theorem Bytes.slice {m : Mem} {b : Val} {bytes : List UInt8}
    (loaded : Bytes m b bytes) (off n : Nat) :
    Bytes m (b + BitVec.ofNat 64 off) ((bytes.drop off).take n) := by
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_take, List.getElem_drop]
  have width : off + j < bytes.length := by
    simp only [List.length_take, List.length_drop] at fit
    have available := Nat.min_le_right n (bytes.length - off)
    omega
  exact loaded (off + j) width

structure HeaderCopyResult (p : Program) (initial before out : Cpu) (c : Callee)
    (offset : Nat) (bytes : List UInt8) : Prop where
  pc : out.rip = p.wrapper + BitVec.ofNat 64 (c.site + 5)
  live : out.ms = none
  stack : out.regs.get .rsp = privateStack initial
  kept : Discv5.Copy.X86_64.kept out = Discv5.Copy.X86_64.kept before
  images : Images p out
  endPtr : out.regs.rax = initial.regs.rdx + BitVec.ofNat 64 (offset + bytes.length)
  data : Bytes out.mem (initial.regs.rdx + BitVec.ofNat 64 offset) bytes
  frame : ∀ x, ¬(headerSlice initial offset bytes.length).Contains x → ¬(childSlot initial).Contains x →
    out.mem.read x = before.mem.read x

theorem Entry.header_copy_data {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : NodeId} {bytes : List UInt8} (entry : Entry p a initial packet node)
    (c : Callee) (pc : before.rip = c.pc p) (sp : before.regs.get .rsp = privateStack initial)
    (loan : CopyLoan p initial (CallState before (c.target p)) packet.size)
    {src : Region} {dst : Nat} (destinationFits : dst + bytes.length ≤ 1064)
    (source : before.regs.rsi = src.base) (sourceValid : src.Valid) (sourceCount : src.bytes = bytes.length)
    (sourceApart : (childSlot initial).Disjoint src)
    (destination : before.regs.rdi = initial.regs.rdx + BitVec.ofNat 64 dst)
    (count : before.regs.rdx.toNat = bytes.length)
    (slice : Bytes before.mem src.base bytes) :
    ∃ out events, Discv5.Copy.X86_64.Completed (CallState before (c.target p)) out events ∧
      events.length = bytes.length + 4 ∧ HeaderCopyResult p initial before out c dst bytes := by
  let child := CallState before (c.target p)
  let dstRegion := headerSlice initial dst bytes.length
  obtain ⟨out, trace, ran, ticks, running, lastSP, lastPC, kept, endPtr, copied, _, frame⟩ :=
    entry.copy_returns loan
  have sameSource : child.regs.rsi = src.base := source
  have sameDest : child.regs.rdi = initial.regs.rdx + BitVec.ofNat 64 dst := destination
  have sameCount : child.regs.rdx.toNat = bytes.length := count
  have guarded (x : Val) (outside : ¬dstRegion.Contains x) : out.mem.read x = child.mem.read x := by
    apply frame x
    change ¬(⟨child.regs.rdi, child.regs.rdx.toNat⟩ : Region).Contains x
    rw [sameDest, sameCount]
    exact outside
  have newImages : Images p out := entry.images_frame loan.images (fun x held =>
    guarded x (fun hit => entry.apart x held (.inl
      (regionSlice_inside _ _ _ entry.headerPlaced destinationFits x hit))))
  have childBytes : Bytes child.mem src.base bytes := by
    intro j fit
    have atSource := caller_region_contains_offset src sourceValid j (sourceCount ▸ fit)
    exact (call_write_frame sp entry.child_slot_valid (fun hit => sourceApart _ ⟨hit, atSource⟩)).trans (slice j fit)

  rw [sameSource, sameDest, sameCount] at copied
  have returnedPC : out.rip = p.wrapper + BitVec.ofNat 64 (c.site + 5) := by
    rw [lastPC, call_return_slot, pc, Callee.pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  have returnedSP : out.regs.get .rsp = privateStack initial := by
    change out.regs.rsp = _
    rw [lastSP]
    change before.regs.get .rsp - 8#64 + 8#64 = _
    rw [BitVec.sub_add_cancel, sp]
  have countBV : child.regs.rdx = BitVec.ofNat 64 bytes.length := by
    rw [← sameCount]
    simp
  have pointer : out.regs.rax = initial.regs.rdx + BitVec.ofNat 64 (dst + bytes.length) := by
    rw [endPtr, sameDest, countBV, BitVec.ofNat_add, BitVec.add_assoc]
  exact ⟨out, trace, ran, ticks.trans (congrArg (· + 4) sameCount),
    ⟨returnedPC, running, returnedSP, kept, newImages, pointer, childBytes.copy copied,
      fun x outside noSlot => (guarded x outside).trans (call_write_frame sp entry.child_slot_valid noSlot)⟩⟩

theorem Entry.plain_copy_data {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : NodeId} {bytes : List UInt8} (entry : Entry p a initial packet node)
    (c : Callee) (target : c.target p = p.copy) (pc : before.rip = c.pc p)
    (sp : before.regs.get .rsp = privateStack initial) (live : before.ms = none)
    (forward : before.flags.df = false) (images : Images p before)
    {src dst : Nat} (sourceFits : src + bytes.length ≤ 496) (destinationFits : dst + bytes.length ≤ 1064)
    (source : before.regs.rsi = plaintextBase initial + BitVec.ofNat 64 src)
    (destination : before.regs.rdi = initial.regs.rdx + BitVec.ofNat 64 dst)
    (count : before.regs.rdx.toNat = bytes.length)
    (slice : Bytes before.mem (plaintextBase initial + BitVec.ofNat 64 src) bytes) :
    ∃ out events, Discv5.Copy.X86_64.Completed (CallState before (c.target p)) out events ∧
      events.length = bytes.length + 4 ∧ HeaderCopyResult p initial before out c dst bytes := by
  let region := clearSlice initial src bytes.length
  have fits : 1976 + src + bytes.length ≤ (stackRegion initial).bytes := by
    change 1976 + src + bytes.length ≤ 2544
    omega
  have base := clear_slice_base initial src bytes.length
  exact entry.header_copy_data c pc sp
    (entry.plain_copy_loan c target pc sp live forward images sourceFits destinationFits source destination count)
    destinationFits (source.trans base.symm) (regionSlice_valid _ _ _ entry.stack_valid fits) rfl
    (regionSlices_disjoint _ 1424 8 (1976 + src) bytes.length entry.stack_valid (by omega) fits)
    destination count (by simpa only [base] using slice)

end Discv5.PacketDecode.X86_64
