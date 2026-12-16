import ImportedProofs.Discv5PacketEncode.X86_64CipherScope

namespace Discv5.PacketEncode.X86_64

open Crypto.Baseline
open Crypto.AES128CTR.X86_64
open EthLibPacket.Networking.Discv5
open Crypto.Poly1305.X86_64 (Readable Writable)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 30000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {a : Authdata} {f : Discv5.PacketEncode.Frame}
    {image : Address → Prop} {base link : Address} {s : X86.Cpu} {auth : Authority}

/-- Only the writable stack interval and output, and the three input byte
    ranges, need data permissions. Code and literal grants are separate. -/
structure MaskGrants (auth : Authority) (l : Layout) (f : Discv5.PacketEncode.Frame) : Prop where
  stackRead : ∀ p, f.ctr.Contains p → Readable auth p
  stackWrite : ∀ p, f.ctr.Contains p → Writable auth p
  keyRead : ∀ p, l.maskingBlock.Contains p → Readable auth p
  ivRead : ∀ p, l.counterBlock.Contains p → Readable auth p
  inputRead : ∀ p, f.plain.Contains p → Readable auth p
  outputRead : ∀ p, f.masked.Contains p → Readable auth p
  outputWrite : ∀ p, f.masked.Contains p → Writable auth p

theorem mask_regions (site : MaskSite l f link s) (w : Workspace l f i image)
    (arch : f.isa = .x86_64) (sizes : Buffers l i a)
    (data : MaskData (byteView s.mem) l f i a)
    (grants : MaskGrants auth l f)
    (loaded : ∀ p, maskImage base p → image p)
    (literals : CtrLiteralsAuthority base auth) :
    WrapperCallRegions base auth s 520 520 := by
  obtain ⟨key,iv,plain,masked,allocation⟩ := site.regions w.stack arch
  obtain ⟨ivIn,_,_,keyIn⟩ := w.valid.cipher_regions
  have plainIn : Segment.Inside f.plain f.stack := (w.stack.area_address 2).2
  have maskIn : Segment.Inside f.masked f.stack := (w.stack.area_address 3).2
  have off : s.mem.readSize .q (s.regs.get .rdx + 8#64) = 24#64 := by
    rw [byteView_read64,site.arg2]
    exact data.input.offset
  have count : wrapperInputCount s = BitVec.ofNat 64 (plainHeader i a).size := by
    rw [wrapperInputCount,byteView_read64,site.arg2]
    exact data.input.count
  have capacity : wrapperOutputCapacity s = 520#64 := by
    rw [wrapperOutputCapacity,byteView_read64,site.arg3]
    exact data.capacity
  have payload : (s.mem.readSize .q (s.regs.get .rdx + 8#64)).toNat + (wrapperInputCount s).toNat ≤ 520 := by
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
  have notLiteral (p) (hit : f.stack.Contains p) (read : (literalRegion base).Contains p) : False :=
    w.stack_shared p hit (.inl (loaded p (.inr read)))
  have subframe : Segment.Inside (wrapperFrameRegion s) f.ctr := by
    rw [← allocation]
    have valid : (wrapperAllocation s).Valid := allocation.symm ▸ w.stack.ctr_area.1
    have sub := Segment.slice (off := 664) (count := 768) valid (by
      change 664 + 768 ≤ 1432
      decide)
    change Segment.Inside ⟨wrapperStack s - 664#64 + 664#64,768⟩ _ at sub
    rw [BitVec.sub_add_cancel] at sub
    exact sub
  have entry : WrapperEntryRegions auth s 520 520 := by
    constructor
    all_goals try rw [plain]
    all_goals try rw [masked]
    · exact plainIn.1
    · exact maskIn.1
    · exact subframe.1
    · decide
    · decide
    · exact fun p h => privateIn p ⟨subframe.2 p h.1,h.2⟩
    · exact fun p h => privateOut p ⟨subframe.2 p h.1,h.2⟩
    · exact grants.inputRead
    · exact grants.outputRead
    · exact fun p h => grants.stackRead p (subframe.2 p h)
    · exact fun p h => grants.stackWrite p (subframe.2 p h)
  have success : WrapperSuccessRegions base auth s 520 520 := by
    refine ⟨entry,?_,?_,?_,?_,?_,?_,?_,payload,room,?_,literals⟩
    all_goals first | rw [allocation] | rw [key] | rw [iv] | rw [masked]
    · exact w.stack.ctr_area.1
    · exact grants.stackRead
    · exact grants.stackWrite
    · exact keyIn.1
    · exact grants.keyRead
    · exact ivIn.1
    · exact grants.ivRead
    · exact grants.outputWrite
  refine ⟨success,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try rw [allocation]
  all_goals try rw [key]
  all_goals try rw [iv]
  all_goals try rw [plain]
  all_goals try rw [masked]
  · exact privateIn
  · exact privateOut
  · exact privateKey
  · exact privateIV
  · exact fun p h => notLiteral p (w.stack.ctr_area.2 p h.1) h.2
  · exact w.stack.area_disjoint (j := 2) (k := 3) (by decide)
  · exact fun p h => notIV p (maskIn.2 p h.2) h.1
  · exact fun p h => notLiteral p (maskIn.2 p h.1) h.2

end Discv5.PacketEncode.X86_64
