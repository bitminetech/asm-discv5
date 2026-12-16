import ImportedProofs.Discv5PacketEncode.X86_64MaskStage
import ImportedProofs.Discv5PacketEncode.X86_64SealStage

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

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}


open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.AES128CTR.X86_64 (CtrScheduledRun)

theorem same_linked_end {Image : Type} {family : Family Image}
    {peer : Peer (packetScope l f text)} {tick : Nat}
    {t u : Cpu} {xs}
    (left : LinkedSchedule family auth peer tick s xs t)
    (right : LinkedSchedule family auth peer tick s xs u) : t = u := by
  induction left generalizing u with
  | nil => cases right; rfl
  | step _ _ _ _ _ _ ih =>
    cases right with
    | step _ _ _ _ _ rest => exact ih rest

theorem same_ctr_end {peer : Peer (packetScope l f text)} {tick : Nat}
    {t u : Cpu} {xs}
    (left : CtrScheduledRun base auth peer tick s xs t)
    (right : CtrScheduledRun base auth peer tick s xs u) : t = u := by
  induction left generalizing u with
  | nil => cases right; rfl
  | step _ _ _ _ _ _ _ ih =>
    cases right with
    | step _ _ _ _ _ _ rest => exact ih rest

end Discv5.PacketEncode.X86_64
