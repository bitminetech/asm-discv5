import ImportedProofs.Discv5SendMessage.X86_64Resume
import ImportedProofs.Discv5SendMessage.Transfer

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {t : Cpu}


theorem copy_frame {g} {trace} (code : Address → Prop)
    (dst : s.regs.rdi = l.outgoingId.base) (len : s.regs.rdx.toNat = 32)
    (run : PacketEncode.X86_64.CopyEffect g s t trace) :
    Changes (scope l code).protected (byteView s.mem) (byteView t.mem) l.outgoingId.Contains := by
  intro q _ outside
  apply run.frame
  change ¬ (Discv5.Baseline.Region.mk (s.regs.rdi) (s.regs.rdx.toNat)).Contains q
  rw [dst,len]
  exact outside

theorem prefix_frame {base : Address} {trace} (code : Address → Prop)
    (dst : s.regs.rdi = l.nonce.base) (len : (StoreBE.X86_64.output s).size = 4)
    (run : PrefixEffect base s t trace) :
    Changes (scope l code).protected (byteView s.mem) (byteView t.mem) (noncePrefix l).Contains := by
  intro q _ outside
  apply run.frame
  change ¬ (Discv5.Baseline.Region.mk (s.regs.rdi) ((StoreBE.X86_64.output s).size)).Contains q
  rw [dst,len]
  exact outside

end Discv5.SendMessage.X86_64
