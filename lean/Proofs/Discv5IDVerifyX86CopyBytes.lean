import Proofs.Discv5IDVerifyX86Copy
import Proofs.Discv5IDVerifyOctets
import Proofs.X86_64.Memory

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open AES128GHASH.RV64 (octets)
open Discv5.Copy.X86_64 (readBytes)

private theorem memory_bytes_succ (p : Val) (n : Nat) :
    (p + 1#64 + BitVec.ofNat 64 n) = p + BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [BitVec.add_comm (1#64)]

theorem octets_readBytes (m : Mem) (p : Val) (n : Nat) :
    octets (byteView m) p n = (readBytes m p n).map UInt8.ofBitVec := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [readBytes, List.map_cons, ← ih]
    rw [octets, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [byteView_read, List.cons.injEq]
    constructor
    · exact congrArg (fun addr => UInt8.ofBitVec (m.read addr)) (BitVec.add_zero p)
    · unfold octets
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, byteView_read]
      exact congrArg (fun addr => UInt8.ofBitVec (m.read addr)) (memory_bytes_succ p i).symm

theorem CopyResult.octets {part : Piece} {base : Val} {s out : Cpu} (done : CopyResult part base s out) :
    octets (byteView out.mem) (s.regs.get .rdi) (s.regs.get .rdx).toNat =
      octets (byteView s.mem) (s.regs.get .rsi) (s.regs.get .rdx).toNat := by
  rw [octets_readBytes, octets_readBytes]
  exact congrArg (List.map UInt8.ofBitVec) done.copied

end Discv5.IDVerify.X86_64
