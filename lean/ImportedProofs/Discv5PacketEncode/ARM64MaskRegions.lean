import ImportedProofs.Discv5PacketEncode.ARM64CipherScope

namespace Discv5.PacketEncode.ARM64

open Crypto.Baseline
open Crypto.AES128CTR.ARM64
open EthLibPacket.Networking.Discv5


set_option maxRecDepth 30000
set_option maxHeartbeats 2600000

variable {l : Layout} {i : Input} {a : Authdata} {f : Discv5.PacketEncode.Frame}
    {image : Address → Prop} {base link : Address} {s : Arm64.State}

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
    (arch : f.isa = .arm64) (sizes : Buffers l i a)
    (data : MaskData s.mem l f i a)
    (grants : MaskGrants s.mem l f) :
    WrapperSuccessRegions s 520 520 := by
  obtain ⟨key,iv,plain,masked,allocation⟩ := site.regions w.stack arch
  obtain ⟨ivIn,_,_,keyIn⟩ := w.valid.cipher_regions
  have plainIn : Segment.Inside f.plain f.stack := (w.stack.area_address 2).2
  have maskIn : Segment.Inside f.masked f.stack := (w.stack.area_address 3).2
  have off : wrapperPayloadOffset s = 24#64 := by
    rw [wrapperPayloadOffset,site.arg2]
    exact data.input.offset
  have count : inputCount s = BitVec.ofNat 64 (plainHeader i a).size := by
    rw [inputCount,site.arg2]
    exact data.input.count
  have capacity : outputCapacity s = 520#64 := by
    rw [outputCapacity,site.arg3]
    exact data.capacity
  have payload : (wrapperPayloadOffset s).toNat + (inputCount s).toNat ≤ 520 := by
    have bound := sizes.clearLen
    have fit := sizes.shortBound
    rw [off,count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change 24 + (plainHeader i a).size ≤ 520
    omega
  have room : (outputCapacity s).toNat ≤ 520 := by rw [capacity]; decide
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
  obtain ⟨_,_,available,aligned⟩ := crypto_stack w.stack arch s site.stack
  constructor
  all_goals try rw [key]
  all_goals try rw [iv]
  all_goals try rw [plain]
  all_goals try rw [masked]
  all_goals try rw [allocation]
  · omega
  · exact aligned
  · exact plainIn.1
  · exact maskIn.1
  · exact keyIn.1
  · exact ivIn.1
  · rw [off]; decide
  · exact payload
  · exact room
  · exact privateIn
  · exact privateOut
  · exact privateKey
  · exact privateIV
  · exact w.stack.area_disjoint (j := 3) (k := 2) (by decide)
  · exact fun p h => notIV p (maskIn.2 p h.1) h.2
  · exact fun p h => notKey p (maskIn.2 p h.1) h.2
  · exact grants.stackRead
  · exact grants.stackWrite
  · exact grants.keyRead
  · exact grants.ivRead
  · exact grants.inputRead
  · exact grants.outputRead
  · exact grants.outputWrite

end Discv5.PacketEncode.ARM64
