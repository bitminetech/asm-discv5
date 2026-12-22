import ImportedProofs.Discv5PacketEncode.RISCV64CipherScope

namespace Discv5.PacketEncode.RISCV64

open Crypto.Baseline
open Crypto.AES128CTR.RISCV64
open EthLibPacket.Networking.Discv5


set_option maxRecDepth 30000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {a : Authdata} {f : Discv5.PacketEncode.Frame}
    {image : Address → Prop} {base link : Address} {s : Crypto.RISCV64.CPU}

/-- Only the writable stack interval and output, and the three input byte
    ranges, need data permissions. Code and literal grants are separate. -/
structure MaskGrants (m : Arm64.Memory) (l : Layout) (f : Discv5.PacketEncode.Frame) : Prop where
  stackRead : ∀ p, f.ctr.Contains p → m.canRead p 1 = true
  stackWrite : ∀ p, f.ctr.Contains p → m.canWrite p 1 = true
  keyRead : ∀ p, l.maskingBlock.Contains p → m.canRead p 1 = true
  ivRead : ∀ p, l.counterBlock.Contains p → m.canRead p 1 = true
  inputRead : ∀ p, f.plain.Contains p → m.canRead p 1 = true
  outputRead : ∀ p, f.masked.Contains p → m.canRead p 1 = true
  outputWrite : ∀ p, f.masked.Contains p → m.canWrite p 1 = true

theorem mask_regions (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (sizes : Buffers l i a)
    (data : MaskData s.mem l f i a)
    (grants : MaskGrants s.mem l f)
    (loaded : ∀ p, maskImage base p → image p)
    (constantValid : (constantRegion base).Valid)
    (constantAligned : (constantRegion base).base.toNat % 8 = 2)
    (constants : ∀ p, (constantRegion base).Contains p → s.mem.canRead p 1 = true) :
    WrapperCallRegions base s 520 520 := by
  obtain ⟨key,iv,plain,masked,allocation⟩ := site.regions w.stack arch
  obtain ⟨ivIn,_,_,keyIn⟩ := w.valid.cipher_regions
  have plainIn : Segment.Inside f.plain f.stack := (w.stack.area_address 2).2
  have maskIn : Segment.Inside f.masked f.stack := (w.stack.area_address 3).2
  have off : s.mem.read64 (s.reg 12#5 + 8#64) = 24#64 := by
    rw [site.arg2]
    exact data.input.offset
  have count : wrapperInputCount s = BitVec.ofNat 64 (plainHeader i a).size := by
    rw [wrapperInputCount,site.arg2]
    exact data.input.count
  have capacity : wrapperOutputCapacity s = 520#64 := by
    rw [wrapperOutputCapacity,site.arg3]
    exact data.capacity
  have payload : (s.mem.read64 (s.reg 12#5 + 8#64)).toNat + (wrapperInputCount s).toNat ≤ 520 := by
    have bound := sizes.clearLen
    have fit := sizes.shortBound
    rw [off,count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change 24 + (plainHeader i a).size ≤ 520
    omega
  have room : (wrapperOutputCapacity s).toNat ≤ 520 := by rw [capacity]; decide
  have notKey (p) (hit : f.stack.Contains p) (read : l.maskingBlock.Contains p) : False :=
    w.stack_shared p hit (.inr (.inl (keyIn.2 p read)))
  have notIV (p) (hit : f.stack.Contains p) (read : l.counterBlock.Contains p) : False :=
    w.stack_header p hit (ivIn.2 p read)
  have privateKey : f.ctr.Disjoint l.maskingBlock :=
    fun p h => notKey p (w.stack.ctr_area.2 p h.1) h.2
  have privateIV : f.ctr.Disjoint l.counterBlock :=
    fun p h => notIV p (w.stack.ctr_area.2 p h.1) h.2
  have privateIn : f.ctr.Disjoint f.plain := w.stack.ctr_apart 2 (by decide)
  have privateOut : f.ctr.Disjoint f.masked := w.stack.ctr_apart 3 (by decide)
  have notLiteral (p) (hit : f.stack.Contains p) (read : (constantRegion base).Contains p) : False :=
    w.stack_shared p hit (.inl (loaded p (.inr read)))
  have subframe : Segment.Inside (wrapperFrameRegion s) f.ctr := by
    rw [← allocation]
    have valid : (wrapperAllocation s).Valid := allocation.symm ▸ w.stack.ctr_area.1
    have sub := Segment.slice (off := 672) (count := 816) valid (by
      change 672 + 816 ≤ 1488
      decide)
    change Segment.Inside ⟨s.reg 2#5 - 1488#64 + 672#64,816⟩ _ at sub
    change Segment.Inside ⟨s.reg 2#5 - 816#64,816⟩ _
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc] at sub
    rw [BitVec.sub_eq_add_neg]
    exact sub
  have entry : WrapperEntryRegions s 520 520 := by
    obtain ⟨_,_,available,aligned⟩ := crypto_stack w.stack arch s site.stack
    constructor
    all_goals try rw [plain]
    all_goals try rw [masked]
    · exact plainIn.1
    · exact maskIn.1
    · decide
    · decide
    · rw [site.arg2]; exact w.stack.area_aligned 2
    · rw [site.arg3]; exact w.stack.area_aligned 3
    · exact aligned
    · omega
    · exact fun p h => privateIn p ⟨subframe.2 p h.1,h.2⟩
    · exact fun p h => privateOut p ⟨subframe.2 p h.1,h.2⟩
    · exact grants.inputRead
    · exact grants.outputRead
    · exact fun p h => grants.stackRead p (subframe.2 p h)
    · exact fun p h => grants.stackWrite p (subframe.2 p h)
  obtain ⟨_,_,available,aligned⟩ := crypto_stack w.stack arch s site.stack
  have expand : WrapperExpandRegions base s := by
    refine ⟨by omega,aligned,?_,?_,?_,?_,?_,constantValid,constantAligned,constants⟩
    · rw [allocation]; exact grants.stackRead
    · rw [allocation]; exact grants.stackWrite
    · rw [key]; exact keyIn.1
    · rw [site.arg0]; exact w.valid.destination.2
    · rw [key]; exact grants.keyRead
  have xor : WrapperXorRegions s 520 := by
    refine ⟨?_,?_,?_,payload⟩
    · rw [iv]; exact ivIn.1
    · rw [iv]; exact grants.ivRead
    · rw [wrapperSource,off,site.arg2,BitVec.toNat_add]
      have valid : f.plain.base.toNat + 520 ≤ 2^64 := plainIn.1
      have align : f.plain.base.toNat % 8 = 0 := w.stack.area_aligned 2
      change (24 + f.plain.base.toNat) % 2^64 % 8 = 0
      omega
  refine ⟨entry,expand,xor,room,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try rw [allocation]
  all_goals try rw [key]
  all_goals try rw [iv]
  all_goals try rw [plain]
  all_goals try rw [masked]
  · exact grants.outputWrite
  · exact privateIn
  · exact privateOut
  · exact privateKey
  · exact privateIV
  · exact fun p h => notLiteral p (w.stack.ctr_area.2 p h.1) h.2
  · exact fun p h => notLiteral p (maskIn.2 p h.1) h.2
  · exact w.stack.area_disjoint (j := 2) (k := 3) (by decide)
  · exact fun p h => notIV p (maskIn.2 p h.2) h.1

end Discv5.PacketEncode.RISCV64
