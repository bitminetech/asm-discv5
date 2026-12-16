import ImportedProofs.Discv5SendMessage.ARM64Random
import Proofs.Discv5SendMessageARM64Prefix
import Proofs.Discv5PacketEncodeARM64Copy
import Equal.Discv5CopyARM64
import Equal.Discv5StoreBEARM64

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open Discv5.StoreBE.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : State}

theorem copy_identifier (entry : Copy.ARM64.Entry s)
    (dst : Copy.ARM64.destination s = l.outgoingId.base) (src : Copy.ARM64.source s = l.sourceId.base)
    (len : Copy.ARM64.size s = 32) (data : PacketEncode.Bytes s.mem l.sourceId.base i.localId.toList) :
    ∃ t trace, PacketEncode.ARM64.CopyEffect s t trace ∧
      PacketEncode.Bytes t.mem l.outgoingId.base i.localId.toList := by
  obtain ⟨t,trace,eff⟩ := PacketEncode.ARM64.copy_effect ARM64.discv5_copy.equal entry
  refine ⟨t,trace,eff,data.transfer ?_⟩
  intro k fit
  have valid : k < 32 := by simpa using fit
  have byte := eff.bytes k (by rw [len]; exact valid)
  rw [dst,src] at byte
  exact byte

theorem write_prefix {base : Address} {j : Nat}
    (entry : StoreBE.ARM64.Entry base s)
    (width : (StoreBE.ARM64.output s).size = 4)
    (dst : s.readReg64 .x0 = l.nonce.base)
    (value : s.readReg64 .x1 = (i.sessions j).counter+1) :
    ∃ t trace, PrefixEffect base s t trace ∧
      ∀ k < 4, t.mem.read8 (l.nonce.base + BitVec.ofNat 64 k) =
        StoreBE.byteAt ((i.sessions j).counter+1) (4-1-k) := by
  obtain ⟨t,trace,eff⟩ := prefix_effect ARM64.discv5_store_be.equal entry width
  refine ⟨t,trace,eff,?_⟩
  intro k hk
  rw [← dst,← value,← StoreBE.encode_get _ _ _ hk]
  have data := eff.bytes
  rw [StoreBE.ethlibEncode_eq_encode] at data
  have eq := congrArg (fun xs => xs[k]?) data
  dsimp only at eq
  rw [List.getElem?_eq_getElem (by simpa using hk : k < (StoreBE.encode (s.readReg64 .x1) 4).length)] at eq
  apply Option.some.inj
  refine Eq.trans ?_ eq
  have split : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases split with rfl | rfl | rfl | rfl <;> simp [Memory.readBytes,BitVec.add_assoc]

end Discv5.SendMessage.ARM64
