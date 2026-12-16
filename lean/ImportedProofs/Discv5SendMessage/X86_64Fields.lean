import ImportedProofs.Discv5SendMessage.X86_64Random
import Proofs.Discv5SendMessageX86_64Prefix
import Proofs.Discv5PacketEncodeX86_64Copy
import Equal.Discv5CopyX86_64
import Equal.Discv5StoreBEX86_64

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open Discv5.StoreBE.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

variable {l : Layout} {i : Input} {s : Cpu}

theorem copy_identifier {g} (entry : Copy.X86_64.Entry g s)
    (dst : s.regs.rdi = l.outgoingId.base) (src : s.regs.rsi = l.sourceId.base)
    (len : s.regs.rdx.toNat = 32) (data : PacketEncode.Bytes (byteView s.mem) l.sourceId.base i.localId.toList) :
    ∃ t trace, PacketEncode.X86_64.CopyEffect g s t trace ∧
      PacketEncode.Bytes (byteView t.mem) l.outgoingId.base i.localId.toList := by
  obtain ⟨t,trace,eff⟩ := PacketEncode.X86_64.copy_effect X86_64.discv5_copy.equal entry
  refine ⟨t,trace,eff,data.transfer ?_⟩
  intro k fit
  have valid : k < 32 := by simpa using fit
  have byte := eff.bytes k (by rw [len]; exact valid)
  rw [dst,src] at byte
  exact byte

theorem write_prefix {base : Address} {j : Nat}
    (entry : StoreBE.X86_64.Entry base s)
    (width : (StoreBE.X86_64.output s).size = 4)
    (dst : s.regs.rdi = l.nonce.base)
    (value : s.regs.rsi = (i.sessions j).counter+1) :
    ∃ t trace, PrefixEffect base s t trace ∧
      ∀ k < 4, (byteView t.mem).read8 (l.nonce.base + BitVec.ofNat 64 k) =
        StoreBE.byteAt ((i.sessions j).counter+1) (4-1-k) := by
  obtain ⟨t,trace,eff⟩ := prefix_effect X86_64.discv5_store_be.equal entry width
  refine ⟨t,trace,eff,?_⟩
  intro k hk
  rw [← dst,← value,← StoreBE.encode_get _ _ _ hk]
  have data := eff.bytes
  rw [StoreBE.ethlibEncode_eq_encode] at data
  have eq := congrArg (fun xs => xs[k]?) data
  dsimp only at eq
  rw [List.getElem?_eq_getElem (by simpa using hk : k < (StoreBE.encode (s.regs.rsi) 4).length)] at eq
  apply Option.some.inj
  refine Eq.trans ?_ eq
  unfold outputBytes
  rw [width,List.getElem?_map,List.getElem?_range hk]
  rfl

end Discv5.SendMessage.X86_64
