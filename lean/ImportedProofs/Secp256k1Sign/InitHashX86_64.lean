import ImportedProofs.Secp256k1Sign.InitHash
import ImportedProofs.Secp256k1Sign.InitExpandX86_64
import ImportedProofs.Secp256k1Sign.HashX86_64
import Equal.Discv5HashX86_64

namespace Discv5.Init.X86_64
open Discv5.IDSign (digest_octets)
open AES128GHASH.RV64 (octets)
set_option maxHeartbeats 1900000
set_option maxRecDepth 23000
open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
attribute [local irreducible] Point.mul nodeId

open X86
open Discv5.Hash.X86_64 (messageAt digestMatches)
open Crypto.X86_64 (byteView byteView_read)

theorem Expand.Return.expanded {s t : Cpu} {d : Fn} {p tr}
    (h : Expand.Return s t d p tr) : Expanded (byteView t.mem) (s.regs.get .rsi) d :=
  Init.expanded h.bytes

theorem digest_run {s out : Cpu} {c : Config} {d : Fn} {base sha keccak shaWord keccakWord a trace}
    (admitted : Discv5.Hash.X86_64.Entry base sha keccak shaWord keccakWord s 64 a)
    (run : Discv5.Hash.X86_64.Completed base sha keccak shaWord keccakWord s out 64 trace)
    (selected : s.regs.get .rcx = 1#64) (ok : c.scalar = some d)
    (buffer : Expanded (byteView s.mem) (s.regs.get .rdi) d) :
    out.regs.get .rax = 0 ∧ octets (byteView out.mem) (s.regs.get .rdx) 32 = (nodeId d).toList := by
  have raw : (messageAt s 64).bytes.data.toList =
      octets (byteView s.mem) (s.regs.get .rdi) 64 := by
    simp only [messageAt,List.toList_toArray,octets,byteView_read]
  have h := _root_.X86_64.discv5_hash.equal.reference _ _ _ _ _ _ _ _ _ _ admitted run
  unfold digestMatches at h
  rw [Discv5.Hash.X86_64.reference,selected,if_neg (by decide : (1#64) ≠ 0#64),buffer.digest ok raw rfl] at h
  exact ⟨h.1,digest_octets h.2⟩

end Discv5.Init.X86_64
