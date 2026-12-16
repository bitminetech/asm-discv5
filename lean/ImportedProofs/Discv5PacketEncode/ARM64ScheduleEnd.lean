import ImportedProofs.Discv5PacketEncode.ARM64MaskStage
import ImportedProofs.Discv5PacketEncode.ARM64SealStage

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)


open Crypto.ARM64.Linked (LinkedSchedule)

private theorem same_fetch {first second : Program} {op op' : Instr}
    (one : first.fetchMem s.mem s.pc = some op)
    (two : second.fetchMem s.mem s.pc = some op') : op = op' := by
  unfold Program.fetchMem at one two
  split at one
  · cases one
  split at two
  · cases two
  exact Option.some.inj (one.symm.trans two)

theorem same_linked_end {Image : Type} {family : Image → Program}
    {peer : Peer (packetScope l f text)} {tick : Nat}
    {t u : State} {xs ys}
    (left : LinkedSchedule family peer tick s xs t)
    (right : LinkedSchedule family peer tick s ys u)
    (size : xs.length = ys.length) : t = u := by
  induction left generalizing ys u with
  | nil =>
    cases right with
    | nil => rfl
    | step => simp at size
  | step _ _ _ hit _ _ _ ih =>
    cases right with
    | nil => simp at size
    | step _ _ _ hit' _ _ rest =>
      cases same_fetch hit hit'
      exact ih rest (Nat.succ.inj size)

end Discv5.PacketEncode.ARM64
