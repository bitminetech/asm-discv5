import ImportedProofs.Discv5SendMessage.ARM64Resume
import ImportedProofs.Discv5SendMessage.Transfer

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {t : State}


theorem copy_frame {trace} (v : l.Valid i) (code : Address → Prop)
    (dst : Copy.ARM64.destination s = l.outgoingId.base) (len : Copy.ARM64.size s = 32)
    (run : PacketEncode.ARM64.CopyEffect s t trace) :
    Changes (scope l code).protected s.mem t.mem l.outgoingId.Contains := by
  intro q _ outside
  apply Crypto.ARM64.Imported.read8_of_cell
  apply run.frame
  rw [dst,len]
  rintro ⟨k,hk,rfl⟩
  exact outside (caller_region_contains_offset _ (copied_area v).1 k hk)

theorem prefix_frame {base : Address} {trace} (code : Address → Prop)
    (dst : s.readReg64 .x0 = l.nonce.base) (len : (StoreBE.ARM64.output s).size = 4)
    (run : PrefixEffect base s t trace) :
    Changes (scope l code).protected s.mem t.mem (noncePrefix l).Contains := by
  intro q _ outside
  apply Crypto.ARM64.Imported.read8_of_cell
  apply run.frame
  change ¬ (Discv5.Baseline.Region.mk (s.readReg64 .x0) ((StoreBE.ARM64.output s).size)).Contains q
  rw [dst,len]
  exact outside

end Discv5.SendMessage.ARM64
