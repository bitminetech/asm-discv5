import ImportedProofs.Secp256k1Sign.RecordDigest
import ImportedProofs.Secp256k1Sign.HashX86_64
import Equal.Discv5HashX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.IDSign (digest_octets)
open AES128GHASH.RV64 (octets)
set_option maxHeartbeats 1900000
set_option maxRecDepth 23000
attribute [local irreducible] content digest

open X86
open Discv5.Hash.X86_64 (messageAt digestMatches)
open Crypto.X86_64 (byteView byteView_read)

theorem digest_run {s out : Cpu} {x : Input} {base sha keccak shaWord keccakWord a trace}
    (admitted : Discv5.Hash.X86_64.Entry base sha keccak shaWord keccakWord s (content x).length a)
    (run : Discv5.Hash.X86_64.Completed base sha keccak shaWord keccakWord s out (content x).length trace)
    (selected : s.regs.get .rcx = 1#64) (fits : (payload x).length ≤ 233)
    (buffer : Buffer (byteView s.mem) (s.regs.get .rdi) (content x)) :
    out.regs.get .rax = 0 ∧ octets (byteView out.mem) (s.regs.get .rdx) 32 = (digest x).toList := by
  have raw : (messageAt s (content x).length).bytes.data.toList =
      octets (byteView s.mem) (s.regs.get .rdi) (content x).length := by
    simp only [messageAt,List.toList_toArray,octets,byteView_read]
  have loaded : messageAt s (content x).length = Hash.stackInput (pack (content x)) := by
    rw [← buffer.packed raw]
    rfl
  have h := _root_.X86_64.discv5_hash.equal.reference _ _ _ _ _ _ _ _ _ _ admitted run
  unfold digestMatches at h
  rw [Discv5.Hash.X86_64.reference,selected,if_neg (by decide : (1#64) ≠ 0#64),content_digest fits loaded] at h
  exact ⟨h.1,digest_octets h.2⟩

end Discv5.RecordBuild.X86_64
