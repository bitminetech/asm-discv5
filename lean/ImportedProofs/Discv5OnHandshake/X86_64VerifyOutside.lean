import ImportedProofs.Discv5OnHandshake.X86_64VerifyPlacement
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

open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.ARM64.Imported (caller_outside_delta)

variable {a : Val}

def widen (r : Baseline.Region) : Region := ⟨r.base,r.size⟩

theorem VerifyStack.payload_piece (st : VerifyStack l s) (part : Piece) :
    Within (widen (part.payloadRegion s)) (payloadPart s) := by
  have eq : widen (part.payloadRegion s) =
      atOffset (payloadPart s) part.payloadOffset part.byteCount := rfl
  rw [eq]
  exact offset_within st.payload.1
    (by change part.payloadOffset + part.byteCount ≤ 155; cases part <;> decide)
    (by cases part <;> decide)

theorem VerifyStack.off_saved (st : VerifyStack l s) (off : ¬(spill s).Contains a) :
    48 ≤ (a - savedBase s).toNat :=
  caller_outside_delta _ st.saved.1 a (fun x => off (st.saved.2 _ x))

theorem VerifyStack.off_payload (st : VerifyStack l s) (off : ¬(spill s).Contains a) :
    ∀ b < 155, a ≠ s.regs.get .rsp - 248#64 + BitVec.ofNat 64 b := by
  rintro b hb rfl
  exact off (st.payload.2 _ (caller_region_contains_offset _ st.payload.1 b hb))

theorem VerifyStack.off_link (st : VerifyStack l s) (off : ¬(spill s).Contains a) :
    ∀ b < 8, a ≠ (hashLinkRegion s).base + BitVec.ofNat 64 b := by
  rintro b hb rfl
  exact off (st.link.2 _ (caller_region_contains_offset _ st.link.1 b hb))

theorem VerifyStack.off_copy (st : VerifyStack l s) (off : ¬(spill s).Contains a) :
    OutsideCopyWrites s a :=
  ⟨st.off_saved off,st.off_link off,fun part x => off (st.payload.2 _ ((st.payload_piece part).2 _ x))⟩

theorem VerifyStack.off_hash (st : VerifyStack l s) (off : ¬(spill s).Contains a) :
    outsideDigestWrites s a :=
  ⟨fun x => off (st.hash.2 _ x),fun x => off (st.digest.2 _ x)⟩

theorem result_placement (v : l.Valid d) (h : SourceLoan l j src s) (st : VerifyStack l s) :
    ResultPlacement s := by
  have off (a : Val) (hit : (output s).Contains a) : ¬(spill s).Contains a :=
    fun x => v.stackScratch _ ⟨st.full.2 _ x,h.outRange.2 _ hit⟩
  exact ⟨fun a x => st.off_saved (off a x),fun a x => st.off_payload (off a x),
    fun a x => st.off_link (off a x),fun a x => st.off_hash (off a x)⟩

end Discv5.IDVerify.X86_64
