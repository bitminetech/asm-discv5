import ImportedProofs.Discv5PacketEncode.CopyRegions
import ImportedProofs.Discv5PacketEncode.ARM64CopyFrame

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {input output : Region} {dst src len : Address} {bytes : List UInt8} {k : Transfer}

variable {l : Layout} {i : Input} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}

structure CopyHost (base : Address) (p : Children) (s : State) (text : Address → Prop) : Prop where
  code : Region.Valid ⟨base,624⟩
  parent : ∀ a, Region.Contains ⟨base,624⟩ a → text a
  image : Copy.ARM64.ImageLoaded p.copy s.mem
  fit : Region.Valid ⟨p.copy,48⟩
  child : ∀ a, Region.Contains ⟨p.copy,48⟩ a → text a
  separate : Region.Disjoint ⟨p.copy,48⟩ ⟨base,624⟩
  read : ∀ a, text a → s.mem.canRead a 1 = true

theorem copy_rights (w : Workspace l f i text) (host : CopyHost base p s text)
    (sp : s.sp = f.workingSP)
    (data : DataRights l f (fun q => s.mem.canRead q 1 = true) (fun q => s.mem.canWrite q 1 = true))
    (zones : CopyRegions l f text input output) : CopyRights base p s input output :=
  ⟨host.code,by rw [sp]; exact w.stack.call_alignment.2.1,host.image,host.fit,
    zones.write.outside w host.parent,zones.write.outside w host.child,host.separate,
    fun q h => data.protected host.read q (zones.read q h).1,
    fun q h => data.writable q (zones.write q h).1⟩

end Discv5.PacketEncode.ARM64
