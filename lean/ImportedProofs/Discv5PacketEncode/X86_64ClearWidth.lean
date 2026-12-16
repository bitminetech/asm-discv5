import ImportedProofs.Discv5PacketEncode.X86_64ClearTag

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

variable {xs : List UInt8} {off : Nat}

theorem clear_size (base : Val) (s : Cpu)
    (w : Workspace l f i text)
    (dst : s.regs.rdi = l.head + 589#64)
    (hi : s.regs.rax.truncate 8 = ((BitVec.ofNat 64 (clear i a).size - 39#64) >>> 8).truncate 8)
    (lo : s.regs.rcx = (BitVec.ofNat 64 (clear i a).size - 39#64))
    (ok : prepare i = .ok a) (pos : 552 + xs.length = 589)
    (prior : ClearPrefix (byteView s.mem) l i xs) :
    let t := sizeBytesWritten s base
    BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
    ClearPrefix (byteView t.mem) l i
      (xs ++ (EthLibPacket.Base.ByteOrder.toBE 2 (authLength a)).toList) := by
  obtain ⟨high,low,keep⟩ := sizeBytes_effect base hi lo
  have second : s.regs.rdi + 1#64 = l.head + 590#64 := by
    rw [dst,BitVec.add_assoc]
    rfl
  rw [dst] at high
  rw [second] at low keep
  rw [dst] at keep
  refine prior.auth_size w pos ok high low ?_
  intro q _ left right
  exact keep q left right

end Discv5.PacketEncode.X86_64
