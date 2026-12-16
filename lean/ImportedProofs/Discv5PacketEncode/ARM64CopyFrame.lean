import ImportedProofs.Discv5PacketEncode.WriteFrame
import ImportedProofs.Discv5PacketEncode.ARM64PayloadRun

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}
    {dst len : Address} {k : Transfer}

theorem copy_frame {t : State} {trace}
    (effect : CopyEffect (copyStart base p k s) t trace)
    (dest : s.readReg64 .x0 = dst) (length : s.readReg64 .x2 = len)
    (fit : Region.Valid ⟨dst,len.toNat⟩) :
    WriteFrame l f text s.mem t.mem ⟨dst,len.toNat⟩ := by
  refine ⟨fit,?_⟩
  intro q _ _ outside
  have same : t.mem.cells q = s.mem.cells q := by
    apply effect.frame
    change ¬∃ j < (s.readReg64 .x2).toNat, q = s.readReg64 .x0 + BitVec.ofNat 64 j
    rw [dest,length]
    rintro ⟨j,inside,rfl⟩
    exact outside (offset_in fit inside)
  exact Crypto.ARM64.Imported.read8_of_cell q same

end Discv5.PacketEncode.ARM64
