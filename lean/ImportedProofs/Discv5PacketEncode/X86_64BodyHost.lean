import ImportedProofs.Discv5PacketEncode.X86_64InitLists
import ImportedProofs.Discv5PacketEncode.X86_64PlainRun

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

theorem mask_length (s : Cpu) (base : Val) :
    let t := aadListState base s
    let u := plainListState base t
    let v := maskListState base u
    v.regs.rcx = s.mem.readSize .q (s.regs.rsp + 2344#64) - 16#64 := by rfl

theorem segment_rights (w : Workspace l f i text)
    (host : HeaderHost base p g l f text s)
    (arch : f.isa = .x86_64)
    (sp : s.regs.rsp = f.workingSP) (k : Segment) :
    CopyRights base p g s (nativeRegion (k.inputOwner l f))
      (nativeRegion (k.outputOwner l f)) (sitePC base (segmentTransfer k).resume) := by
  have valid : Region.Contains ⟨base,extent⟩ (sitePC base (segmentTransfer k).resume) := by
    apply offset_in host.copy.code
    change offsets[(segmentTransfer k).resume.val]! < extent
    cases k <;> decide
  exact copy_rights w host.copy arch sp valid host.site.rights (.segment w k)

end Discv5.PacketEncode.X86_64
