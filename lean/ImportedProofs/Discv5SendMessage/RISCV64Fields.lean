import ImportedProofs.Discv5SendMessage.RISCV64Random
import Proofs.Discv5SendMessageRISCV64Prefix
import Proofs.Discv5PacketEncodeRISCV64Copy
import Equal.Discv5CopyRISCV64
import Equal.Discv5StoreBERISCV64
import Proofs.Discv5PacketEncodeRISCV64SeqCall

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open Discv5.StoreBE.RISCV64 (pointer inputValue)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.PacketEncode.RISCV64 (seqPlacement)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine}

theorem copy_identifier {base} (entry : Copy.RISCV64.Entry (copyPlacement p) base s)
    (dst : Copy.RISCV64.pointer s = l.outgoingId.base) (src : Copy.RISCV64.sourcePointer s = l.sourceId.base)
    (len : (Copy.RISCV64.output s).size = 32) (data : PacketEncode.Bytes (ramView p s) l.sourceId.base i.localId.toList) :
    ∃ t trace, PacketEncode.RISCV64.CopyEffect (copyPlacement p) base s t trace ∧
      PacketEncode.Bytes (ramView p t) l.outgoingId.base i.localId.toList := by
  obtain ⟨t,trace,eff⟩ := PacketEncode.RISCV64.copy_effect RISCV64.discv5_copy.equal entry
  refine ⟨t,trace,eff,data.transfer ?_⟩
  intro k fit
  have valid : k < 32 := by simpa using fit
  have byte := eff.bytes k (by rw [len]; exact valid)
  rw [dst,src] at byte
  exact byte

theorem write_prefix {base : Address} {j : Nat}
    (entry : StoreBE.RISCV64.Entry (seqPlacement p) base s)
    (width : (StoreBE.RISCV64.output s).size = 4)
    (dst : pointer s = l.nonce.base)
    (value : inputValue s = (i.sessions j).counter+1) :
    ∃ t trace, PrefixEffect (seqPlacement p) base s t trace ∧
      ∀ k < 4, (ramView p t).read8 (l.nonce.base + BitVec.ofNat 64 k) =
        StoreBE.byteAt ((i.sessions j).counter+1) (4-1-k) := by
  obtain ⟨t,trace,eff⟩ := prefix_effect RISCV64.discv5_store_be.equal entry width
  refine ⟨t,trace,eff,?_⟩
  intro k hk
  rw [← dst,← value,← StoreBE.encode_get _ _ _ hk]
  have h := eff.bytes ⟨k,hk⟩
  have agree := congrArg (fun xs => xs[k]?) (StoreBE.ethlibEncode_eq_encode (inputValue s) 4)
  dsimp only at agree
  rw [List.getElem?_eq_getElem (by simpa using hk),List.getElem?_eq_getElem (by simpa using hk)] at agree
  exact h.trans (Option.some.inj agree)

end Discv5.SendMessage.RISCV64
