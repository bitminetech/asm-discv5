import ImportedProofs.Discv5OnHandshake.RISCV64VerifyPlacement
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

variable {a : Addr}

theorem VerifyStack.off_saved (st : VerifyStack l s) (off : ¬(spill s).Contains a) :
    ∀ b < 104, a ≠ frameSP s + BitVec.ofNat 64 b := by
  rintro b hb rfl
  exact off (st.saved.2 _ (caller_region_contains_offset _ st.saved.1 b hb))

theorem VerifyStack.off_payload (st : VerifyStack l s) (off : ¬(spill s).Contains a) :
    ∀ b < 155, a ≠ frameSP s + 112#64 + BitVec.ofNat 64 b := by
  rintro b hb rfl
  exact off (st.payload.2 _ (caller_region_contains_offset _ st.payload.1 b hb))

theorem VerifyStack.off_hash (st : VerifyStack l s) (off : ¬(spill s).Contains a) :
    HashExclusion s a :=
  ⟨fun x => off (st.hash.2 _ x),fun x => off (st.sha.2 _ x),fun x => off (st.digest.2 _ x)⟩

theorem VerifyStack.readOnly (st : VerifyStack l s) (v : l.Valid d) (ptr : s.reg 2 = callSP l)
    (keep : Retained l a) (other : ¬(output s).Contains a) : ReadOnlyByte s a := by
  have off := retained_outside (depth := 2240) v (by decide) ptr keep
  exact ⟨st.off_saved off,st.off_payload off,st.off_hash off,fun x => off (st.child.2 _ x),other⟩

end Discv5.IDVerify.RISCV64
