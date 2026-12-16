import ImportedProofs.Discv5PacketEncode.X86_64ChildCost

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

def copyKey (base : Address) (p : Children) (f : Discv5.PacketEncode.Frame)
    (k : Transfer) (dst src len : Address) : ChildKey :=
  .copy p.copy dst src len.toNat (f.workingSP - 8#64) (sitePC base k.resume)

def sequenceKey (base : Address) (l : Layout)
    (f : Discv5.PacketEncode.Frame) : ChildKey :=
  .sequence (l.head + 607#64) 8 (f.workingSP - 8#64) (sitePC base 94)

theorem copy_key (base : Address) (p : Children) {k : Transfer} {dst src len : Address}
    (d : s.regs.rdi = dst) (r : s.regs.rsi = src)
    (n : s.regs.rdx = len) (sp : s.regs.rsp = f.workingSP)
    (ops : LocalTrace) (tr : List Copy.X86_64.Observation) :
    (BlockTrace.copy ops (copyStart base p k s) tr).childKey =
      copyKey base p f k dst src len := by
  have ret : Copy.X86_64.continuation (copyStart base p k s) = sitePC base k.resume :=
    read_write_word s.mem (s.regs.rsp-8#64) (sitePC base k.resume)
  change ChildKey.copy p.copy s.regs.rdi s.regs.rsi s.regs.rdx.toNat (s.regs.rsp - 8#64)
    (Copy.X86_64.continuation (copyStart base p k s)) = _
  rw [ret,d,r,n,sp]
  rfl

theorem sequence_key (base : Address) (p : Children)
    (d : s.regs.rdi = l.head + 607#64) (n : s.regs.rdx = 8#64)
    (sp : s.regs.rsp = f.workingSP)
    (ops : LocalTrace) (tr : List StoreBE.X86_64.Observation) :
    (BlockTrace.sequence ops (sequenceStart base p s) tr).childKey =
      sequenceKey base l f := by
  have ret : Copy.X86_64.continuation (sequenceStart base p s) = sitePC base 94 :=
    read_write_word s.mem (s.regs.rsp-8#64) (sitePC base 94)
  change ChildKey.sequence s.regs.rdi s.regs.rdx.toNat (s.regs.rsp - 8#64)
    (Copy.X86_64.continuation (sequenceStart base p s)) = _
  rw [ret,d,n,sp]
  rfl

end Discv5.PacketEncode.X86_64
