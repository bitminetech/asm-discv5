import ImportedProofs.Discv5OnHandshake.X86_64VerifyArgs
import ImportedProofs.Discv5OnHandshake.VerifyResult

namespace Discv5.IDVerify.X86_64
open OnHandshake (Pointers Source VerifyAreas VerifyData staticKey staticRegion verdict
  keyBuffers decodedHeader identity verify_areas VerifyRead)
open OnHandshake.X86_64 (AtChild Resume Back)
open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice Retained retained_outside)
open PacketEncode.X86_64 (fixedRegs)
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (Region)
open X86
open Crypto.X86_64 (byteView)
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

variable {base : OnHandshake.Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : OnHandshake.Input} {j : Nat} {src : Source} {s : Cpu} {k : LinkLayout}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open SendMessage (offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open OnMessagePacket (packet_stack)

def spill (s : Cpu) := childArea (s.regs.get .rsp) 2064
def nested (s : Cpu) := stackRegion ((s.regs.get .rsp - 256#64)) 1808
def digestPart (s : Cpu) : Region := ⟨s.regs.get .rsp - 248#64 + 160#64,32⟩
def savedPart (s : Cpu) : Region := ⟨Crypto.HMACSHA256.X86_64.savedBase s,48⟩
def payloadPart (s : Cpu) : Region := ⟨s.regs.get .rsp - 248#64,155⟩

structure VerifyStack (l : Layout) (s : Cpu) : Prop where
  full : Within (spill s) l.stack
  room : 1808 ≤ ((s.regs.get .rsp - 256#64)).toNat
  aligned : ((s.regs.get .rsp - 256#64)).toNat % 16 = 8
  top : ((s.regs.get .rsp - 256#64)).toNat + 256 ≤ 2^64
  child : Within (nested s) (spill s)
  saved : Within (savedPart s) (spill s)
  link : Within (hashLinkRegion s) (spill s)
  payload : Within (payloadPart s) (spill s)
  hash : Within ⟨s.regs.get .rsp - 256#64 - 904#64,904⟩ (spill s)
  digest : Within (digestPart s) (spill s)
  distinct : (nested s).Disjoint (digestPart s)
  linkApart : (nested s).Disjoint (hashLinkRegion s)
  payloadApart : (hashLinkRegion s).Disjoint (payloadPart s)

theorem verify_stack (v : l.Valid d) (ptr : s.regs.get .rsp = callSP l)
    (align : (callSP l).toNat % 16 = 8) : VerifyStack l s := by
  obtain ⟨room,sub⟩ := local_slice (depth := 2064) v (by decide) ptr
  have ok : (spill s).Valid := sub.1
  have len : (spill s).bytes = 2064 := rfl
  rw [← ptr] at align
  have lower : ((s.regs.get .rsp - 256#64)).toNat = (s.regs.get .rsp).toNat - 256 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact Nat.le_trans (by decide : 256 ≤ 2064) room)]
    rfl
  have fit := (s.regs.get .rsp).isLt
  have child : nested s = atOffset (spill s) 0 1808 := by
    unfold nested stackRegion atOffset spill childArea
    rw [BitVec.sub_sub,BitVec.add_zero]
    rfl
  have savedEq : savedPart s = atOffset (spill s) 2016 48 := by
    simp only [savedPart,Crypto.HMACSHA256.X86_64.savedBase,atOffset,spill,childArea,Region.mk.injEq,and_true]
    bv_omega
  have linkEq : hashLinkRegion s = atOffset (spill s) 1808 8 := by
    simp only [hashLinkRegion,X86.Regs.get,atOffset,spill,childArea,Region.mk.injEq,and_true]
    bv_omega
  have payloadEq : payloadPart s = atOffset (spill s) 1816 155 := by
    simp only [payloadPart,X86.Regs.get,atOffset,spill,childArea,Region.mk.injEq,and_true]
    bv_omega
  have hashEq : (Region.mk (s.regs.get .rsp - 256#64 - 904#64) 904) = atOffset (spill s) 904 904 := by
    simp only [X86.Regs.get,atOffset,spill,childArea,Region.mk.injEq,and_true]
    bv_omega
  have digestEq : digestPart s = atOffset (spill s) 1976 32 := by
    simp only [digestPart,X86.Regs.get,atOffset,spill,childArea,Region.mk.injEq,and_true]
    bv_omega
  refine ⟨sub,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [child]; exact offset_within ok (by omega) (by decide)
  · rw [savedEq]; exact offset_within ok (by omega) (by decide)
  · rw [linkEq]; exact offset_within ok (by omega) (by decide)
  · rw [payloadEq]; exact offset_within ok (by omega) (by decide)
  · rw [hashEq]; exact offset_within ok (by omega) (by decide)
  · rw [digestEq]; exact offset_within ok (by omega) (by decide)
  · rw [child,digestEq]; exact offsets_apart ok (by decide) (by omega) (by decide) (by decide)
  · rw [child,linkEq]; exact offsets_apart ok (by decide) (by omega) (by decide) (by decide)
  · rw [linkEq,payloadEq]; exact offsets_apart ok (by decide) (by omega) (by decide) (by decide)

end Discv5.IDVerify.X86_64
