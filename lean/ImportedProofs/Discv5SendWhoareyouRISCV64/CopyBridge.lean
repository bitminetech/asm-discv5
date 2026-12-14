import ImportedProofs.Discv5SendWhoareyouRISCV64.CopyEntry
import ImportedProofs.Discv5SendWhoareyouRISCV64.CopyStage

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (Placement codeRegion)

theorem region_byte {r : Region} (fit : r.Valid) {i : Nat} (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at fit
  change _ ≤ (r.base + BitVec.ofNat 64 i).toNat ∧
    (r.base + BitVec.ofNat 64 i).toNat < _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
  exact ⟨by omega, by omega⟩

theorem iv_copy_registers {original current : CPU}
    (scratchPointer : current.reg 26#5 = original.reg 10#5)
    (recordPointer : current.reg 9#5 = original.reg 11#5) :
    CopyRegisters original (Fragment.iv.run current) .iv := by
  obtain ⟨_, _, dst, src, length⟩ := iv_arguments current
  refine ⟨?_, ?_, length⟩
  · change (Fragment.iv.run current).reg 10#5 = original.reg 10#5 + 6800#64
    rw [dst, scratchPointer, BitVec.add_assoc]
    rfl
  · change (Fragment.iv.run current).reg 11#5 = original.reg 11#5 + 72#64
    rw [src, recordPointer]

theorem masked_copy_registers {original current : CPU}
    (packetCursor : current.reg 10#5 = original.reg 10#5 + 6816#64)
    (maskedList : current.reg 19#5 = original.reg 10#5 + 11096#64) :
    CopyRegisters original (Fragment.masked.run current) .masked := by
  obtain ⟨_, dst, src, length, _⟩ := masked_arguments current
  refine ⟨dst.trans packetCursor, ?_, length⟩
  change (Fragment.masked.run current).reg 11#5 = original.reg 10#5 + 11120#64
  rw [src, maskedList, BitVec.add_assoc]
  rfl

theorem segment_cursor {original s out : CPU} {segment : CopySegment} {binary : Binary}
    {base : Addr} {layout : TranslatedMemory} {before child : RegisterMachine}
    (call : LinkedCall binary base segment.callee s layout before child)
    (arguments : CopyRegisters original s segment)
    (cursor : out.reg 10 = Discv5.Copy.RISCV64.pointer child + Discv5.Copy.RISCV64.count child) :
    out.reg 10 = (segment.target original).base + BitVec.ofNat 64 segment.bytes := by
  obtain ⟨_, target⟩ := copy_regions call arguments
  have dst : Discv5.Copy.RISCV64.pointer child = (segment.target original).base :=
    congrArg Region.base target
  have bytes : (segment.target original).size = segment.bytes := by cases segment <;> rfl
  have count := congrArg Region.size target
  change (Discv5.Copy.RISCV64.count child).toNat = (segment.target original).size at count
  rw [bytes] at count
  have countBits : Discv5.Copy.RISCV64.count child = BitVec.ofNat 64 segment.bytes := by
    apply BitVec.eq_of_toNat_eq
    rw [count]
    cases segment <;> rfl
  rw [cursor, dst, countBits]

theorem segment_observed {original s : CPU} {segment : CopySegment} {binary : Binary}
    {base : Addr} {layout : TranslatedMemory} {before child : RegisterMachine}
    (call : LinkedCall binary base segment.callee s layout before child)
    (arguments : CopyRegisters original s segment)
    (scratchFit : (scratch original).Valid) (recordFit : (challengeSlot original).Valid)
    (apart : (challengeSlot original).Disjoint (scratch original))
    (observeScratch : ∀ a, (scratch original).Contains a → layout.observed a)
    (observeRecord : ∀ a, (challengeSlot original).Contains a → layout.observed a) :
    (∀ a, (Discv5.Copy.RISCV64.input child).Contains a → layout.observed a) ∧
    (∀ i < (Discv5.Copy.RISCV64.output child).size,
      layout.observed (Discv5.Copy.RISCV64.pointer child + BitVec.ofNat 64 i)) := by
  obtain ⟨source, target⟩ := copy_regions call arguments
  obtain ⟨_, targetFit, _, sourceIn, targetIn⟩ := segment.geometry scratchFit recordFit apart
  constructor
  · intro a inside
    rw [source] at inside
    exact (sourceIn a inside).elim (observeRecord a) (observeScratch a)
  · intro i inside
    have pointer : Discv5.Copy.RISCV64.pointer child = (segment.target original).base :=
      congrArg Region.base target
    rw [target] at inside
    rw [pointer]
    exact observeScratch _ (targetIn _ (region_byte targetFit inside))

theorem segment_payload {original s out : CPU} {segment : CopySegment} {binary : Binary}
    {base : Addr} {layout : TranslatedMemory} {before child : RegisterMachine}
    (call : LinkedCall binary base segment.callee s layout before child)
    (arguments : CopyRegisters original s segment)
    (scratchFit : (scratch original).Valid) (recordFit : (challengeSlot original).Valid)
    (apart : (challengeSlot original).Disjoint (scratch original))
    (observeScratch : ∀ a, (scratch original).Contains a → layout.observed a)
    (observeRecord : ∀ a, (challengeSlot original).Contains a → layout.observed a)
    (copied : ∀ i < (Discv5.Copy.RISCV64.output child).size,
      layout.observed (Discv5.Copy.RISCV64.pointer child + BitVec.ofNat 64 i) →
      layout.observed (Discv5.Copy.RISCV64.sourcePointer child + BitVec.ofNat 64 i) →
      out.mem.read8 (Discv5.Copy.RISCV64.pointer child + BitVec.ofNat 64 i) =
      s.mem.read8 (Discv5.Copy.RISCV64.sourcePointer child + BitVec.ofNat 64 i)) :
    ∀ i < segment.bytes,
      out.mem.read8 ((segment.target original).base + BitVec.ofNat 64 i) =
      s.mem.read8 ((segment.source original).base + BitVec.ofNat 64 i) := by
  obtain ⟨source, target⟩ := copy_regions call arguments
  obtain ⟨sourceFit, _, _, _, _⟩ := segment.geometry scratchFit recordFit apart
  obtain ⟨input, output⟩ :=
    segment_observed call arguments scratchFit recordFit apart observeScratch observeRecord
  have src : Discv5.Copy.RISCV64.sourcePointer child = (segment.source original).base :=
    congrArg Region.base source
  have dst : Discv5.Copy.RISCV64.pointer child = (segment.target original).base :=
    congrArg Region.base target
  have sourceSize : (segment.source original).size = segment.bytes := by cases segment <;> rfl
  have targetSize : (segment.target original).size = segment.bytes := by cases segment <;> rfl
  intro i inside
  have iTarget : i < (Discv5.Copy.RISCV64.output child).size := by
    rw [target, targetSize]
    exact inside
  have iSource : i < (segment.source original).size := by rwa [sourceSize]
  have observed : layout.observed (Discv5.Copy.RISCV64.sourcePointer child + BitVec.ofNat 64 i) := by
    apply input
    rw [source, src]
    exact region_byte sourceFit iSource
  simpa only [src, dst] using copied i iTarget (output i iTarget) observed

theorem segment_frame {original s : CPU} {segment : CopySegment} {binary : Binary}
    {base : Addr} {layout : TranslatedMemory} {before child : RegisterMachine}
    {p : Placement} {a : Addr}
    (call : LinkedCall binary base segment.callee s layout before child)
    (arguments : CopyRegisters original s segment)
    (targetFit : (segment.target original).Valid)
    (outside : ¬(segment.target original).Contains a)
    (noAlias : ∀ b, (segment.target original).Contains b →
      layout.backing a = layout.backing b → a = b)
    (mapping : ∀ b, p.physical b = layout.backing b) :
    ¬Discv5.Copy.RISCV64.outputBacking p child (layout.backing a).toNat := by
  obtain ⟨_, target⟩ := copy_regions call arguments
  have pointer : Discv5.Copy.RISCV64.pointer child = (segment.target original).base :=
    congrArg Region.base target
  rintro ⟨i, inside, same⟩
  rw [target] at inside
  rw [pointer, mapping] at same
  have hit := region_byte targetFit inside
  exact outside (noAlias _ hit (BitVec.eq_of_toNat_eq same) ▸ hit)

theorem segment_peer_authority {original s : CPU} {segment : CopySegment} {binary : Binary}
    {base : Addr} {layout : TranslatedMemory} {before child : RegisterMachine}
    {p : Placement} {ordinary : Addr → Prop}
    (call : LinkedCall binary base segment.callee s layout before child)
    (arguments : CopyRegisters original s segment)
    (scratchFit : (scratch original).Valid) (recordFit : (challengeSlot original).Valid)
    (apart : (challengeSlot original).Disjoint (scratch original))
    (observeScratch : ∀ a, (scratch original).Contains a → layout.observed a)
    (observeRecord : ∀ a, (challengeSlot original).Contains a → layout.observed a)
    (observeCode : ∀ a, (codeRegion (segment.callee.target binary base)).Contains a →
      layout.observed a)
    (mapping : ∀ a, p.physical a = layout.backing a)
    (ordinaryRAM : ∀ a, ordinary a → p.ordinary a)
    (peer : PeerWrite layout ordinary) :
    CopyPeerAuthority p (segment.callee.target binary base) child peer := by
  obtain ⟨input, output⟩ :=
    segment_observed call arguments scratchFit recordFit apart observeScratch observeRecord
  exact copy_peer_authority mapping ordinaryRAM observeCode input output peer

end Discv5.SendWhoareyou.RISCV64
