import ImportedProofs.Discv5OnHandshake.RISCV64VerifyArgs
import ImportedProofs.Discv5OnHandshake.VerifyResult

namespace Discv5.IDVerify.RISCV64
open OnHandshake (Pointers Source VerifyAreas VerifyData staticKey staticRegion verdict
  keyBuffers decodedHeader identity verify_areas VerifyRead)
open OnHandshake.RISCV64 (AtChild Resume Back)
open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice Retained retained_outside)
open PacketEncode.RISCV64 (fixedRegs ramView view_word)
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (Region)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

variable {base : OnHandshake.Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : OnHandshake.Input} {j : Nat} {src : Source} {s : CPU} {k : LinkLayout} {t : Machine} {p : Placement}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open SendMessage (offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open OnMessagePacket (packet_stack)

def spill (s : CPU) := childArea (s.reg 2) 2240
def nested (s : CPU) := stackRegion (frameSP s) 1936
def digestPart (s : CPU) : Region := ⟨frameSP s + 272#64,32⟩
def savedPart (s : CPU) : Region := ⟨frameSP s,104⟩
def payloadPart (s : CPU) : Region := ⟨frameSP s + 112#64,155⟩

structure VerifyStack (l : Layout) (s : CPU) : Prop where
  full : Within (spill s) l.stack
  room : 1936 ≤ (frameSP s).toNat
  aligned : (frameSP s).toNat % 16 = 0
  top : (frameSP s).toNat + 304 ≤ 2^64
  child : Within (nested s) (spill s)
  saved : Within (savedPart s) (spill s)
  payload : Within (payloadPart s) (spill s)
  sha : Within ⟨frameSP s - 448#64 - 480#64,480⟩ (spill s)
  hash : Within ⟨frameSP s - 448#64,448⟩ (spill s)
  digest : Within (digestPart s) (spill s)
  distinct : (nested s).Disjoint (digestPart s)

theorem verify_stack (v : l.Valid d) (ptr : s.reg 2 = callSP l)
    (align : (callSP l).toNat % 16 = 0) : VerifyStack l s := by
  obtain ⟨room,sub⟩ := local_slice (depth := 2240) v (by decide) ptr
  have ok : (spill s).Valid := sub.1
  have len : (spill s).bytes = 2240 := rfl
  rw [← ptr] at align
  have lower : (frameSP s).toNat = (s.reg 2).toNat - 304 := by
    unfold frameSP
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact Nat.le_trans (by decide : 304 ≤ 2240) room)]
    rfl
  have fit := (s.reg 2).isLt
  have child : nested s = atOffset (spill s) 0 1936 := by
    unfold nested stackRegion atOffset spill childArea frameSP
    rw [BitVec.sub_sub,BitVec.add_zero]
    rfl
  have savedEq : savedPart s = atOffset (spill s) 1936 104 := by
    simp only [savedPart,frameSP,atOffset,spill,childArea,Region.mk.injEq,and_true]
    bv_omega
  have payloadEq : payloadPart s = atOffset (spill s) 2048 155 := by
    simp only [payloadPart,frameSP,atOffset,spill,childArea,Region.mk.injEq,and_true]
    bv_omega
  have shaEq : (Region.mk (frameSP s - 448#64 - 480#64) 480) = atOffset (spill s) 1008 480 := by
    simp only [frameSP,atOffset,spill,childArea,Region.mk.injEq,and_true]
    bv_omega
  have hashEq : (Region.mk (frameSP s - 448#64) 448) = atOffset (spill s) 1488 448 := by
    simp only [frameSP,atOffset,spill,childArea,Region.mk.injEq,and_true]
    bv_omega
  have digestEq : digestPart s = atOffset (spill s) 2208 32 := by
    simp only [digestPart,frameSP,atOffset,spill,childArea,Region.mk.injEq,and_true]
    bv_omega
  refine ⟨sub,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [child]; exact offset_within ok (by omega) (by decide)
  · rw [savedEq]; exact offset_within ok (by omega) (by decide)
  · rw [payloadEq]; exact offset_within ok (by omega) (by decide)
  · rw [shaEq]; exact offset_within ok (by omega) (by decide)
  · rw [hashEq]; exact offset_within ok (by omega) (by decide)
  · rw [digestEq]; exact offset_within ok (by omega) (by decide)
  · rw [child,digestEq]; exact offsets_apart ok (by decide) (by omega) (by decide) (by decide)

end Discv5.IDVerify.RISCV64
