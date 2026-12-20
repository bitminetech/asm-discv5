import ImportedProofs.Secp256k1Sign.EntryX86_64
import ImportedProofs.Secp256k1Sign.Payload
import Proofs.Discv5IDVerifyX86Hash

namespace Discv5.IDSign.X86_64
open X86
open Discv5.Hash.X86_64 (messageAt)
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ARM64.Imported (memoryBytes32)

open AES128GHASH.RV64 (octets)
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000

theorem hashed {s out : Cpu} {x : Input} {base sha keccak shaWord keccakWord a trace}
    (admitted : Discv5.Hash.X86_64.Entry base sha keccak shaWord keccakWord s 155 a)
    (run : Discv5.Hash.X86_64.Completed base sha keccak shaWord keccakWord s out 155 trace)
    (selected : s.regs.get .rcx = 0#64)
    (packed : Copies (byteView s.mem) (s.regs.get .rdi) x) :
    octets (byteView out.mem) (s.regs.get .rdx) 32 = (Crypto.Reference.digest x.preimage).toList := by
  have raw : (messageAt s 155).bytes.data.toList = octets (byteView s.mem) (s.regs.get .rdi) 155 := by
    simp only [messageAt,List.toList_toArray,octets,byteView_read]
  have payload := packed.preimage raw
  have h := (_root_.X86_64.discv5_hash.equal.reference _ _ _ _ _ _ _ _ _ _ admitted run).2
  rw [Discv5.Hash.X86_64.reference,if_pos selected] at h
  change memoryBytes32 (byteView out.mem) (s.regs.get .rdx) =
    (Crypto.Reference.digest (messageAt s 155).bytes).map UInt8.toBitVec at h
  rw [payload] at h
  exact digest_octets h

end Discv5.IDSign.X86_64
