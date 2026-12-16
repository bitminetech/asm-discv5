import ImportedProofs.Discv5PacketEncode.X86_64HeaderHost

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

variable {t : Cpu}

theorem HeaderHost.after_cipher (host : HeaderHost base p g l f text s) (direction : t.flags.df = s.flags.df)
    (frame : ReturnFrame l f text (byteView s.mem) (byteView t.mem)) :
    HeaderHost base p g l f text t := by
  have c := host.copy
  have r := host.sequence
  refine ⟨host.site,⟨c.code,c.parent,direction.trans c.direction,c.target,?_,c.fit,c.child,
    c.separate,c.read,c.exec,c.continuation⟩,
    ⟨r.code,r.parent,?_,r.fit,r.child,r.outside,r.target,r.loop,r.exit,r.continuation⟩,
    host.literal,host.mapped,?_⟩
  · apply Eq.trans _ c.image
    unfold Copy.X86_64.memoryImage
    refine List.map_congr_left fun j hj => congrArg UInt8.ofBitVec ?_
    exact frame.shared _ (.inl (c.child _ (offset_in c.fit (List.mem_range.mp hj))))
  · apply Eq.trans _ r.image
    unfold StoreBE.X86_64.memoryImage
    refine List.map_congr_left fun j hj => congrArg UInt8.ofBitVec ?_
    exact frame.shared _ (.inl (r.child _ (offset_in r.fit (List.mem_range.mp hj))))
  · intro j hj
    have inside := Crypto.ARM64.Imported.caller_region_contains_offset _ host.literal j hj
    exact (frame.shared _ (.inl (host.mapped _ inside))).trans (host.bytes j hj)

theorem HeaderHost.via_return (host : HeaderHost base p g l f text s) (ambient : Ambient s t)
    (frame : ReturnFrame l f text (byteView s.mem) (byteView t.mem)) :
    HeaderHost base p g l f text t :=
  host.after_cipher ambient.direction frame

theorem HeaderHost.transport (host : HeaderHost base p g l f text s) (ambient : Ambient s t)
    (frame : BodyFrame l f text (byteView s.mem) (byteView t.mem)) :
    HeaderHost base p g l f text t :=
  host.via_return ambient frame.toReturnFrame

end Discv5.PacketEncode.X86_64
