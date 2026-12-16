import ImportedProofs.Discv5PacketEncode.ARM64HeaderFetch
import ImportedProofs.Discv5PacketEncode.ARM64PublicationData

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


private theorem empty_path {t : State} (run : Path base calls s [] t) : s = t := by
  cases run
  rfl

private theorem cancel_offset {v w d : Address}
    (same : v + d = w + d) : v = w := by
  have sub := congrArg (fun n => n - d) same
  simpa only [BitVec.add_sub_cancel] using sub

private theorem call_target {d dest ret : Address}
    (path : Path base calls s [(s,.bl d)] (dispatchTo s dest ret)) :
    s.pc + d = dest := by
  cases path with
  | more _ _ rest =>
    have effect := empty_path rest
    exact congrArg State.pc effect
variable {peer peer' : Peer (packetScope l f text)} {tick tick' : Nat}
    {t u v : State} {i' : Input} {a' : Authdata}

theorem MaskExecution.fetches_eq {events events'}
    (left : MaskExecution base p calls l f i a text peer tick s events t)
    (right : MaskExecution base p calls l f i' a' text peer' tick' u events' v) :
    fetches (ctrTrace s ++ [(ctrArgs s,.bl (Transfer.ctr.disp base p))]) =
      fetches (ctrTrace u ++ [(ctrArgs u,.bl (Transfer.ctr.disp base p))]) := by
  obtain ⟨_,one,_⟩ := left
  obtain ⟨_,two,_⟩ := right
  have same := cancel_offset ((call_target one).trans (call_target two).symm)
  change s.pc + 4#64 + 4#64 + 4#64 + 4#64 = u.pc + 4#64 + 4#64 + 4#64 + 4#64 at same
  have place : s.pc = u.pc := cancel_offset (cancel_offset (cancel_offset (cancel_offset (same))))
  cases s; cases u; dsimp only at place; cases place
  rfl

theorem SealExecution.fetches_eq {events events'}
    (left : SealExecution base p calls l f i a text peer tick s events t)
    (right : SealExecution base p calls l f i' a' text peer' tick' u events' v) :
    fetches (gcmTrace s ++ [(gcmArgs s,.bl (Transfer.gcm.disp base p))]) =
      fetches (gcmTrace u ++ [(gcmArgs u,.bl (Transfer.gcm.disp base p))]) := by
  obtain ⟨_,one,_⟩ := left
  obtain ⟨_,two,_⟩ := right
  have same := cancel_offset ((call_target one).trans (call_target two).symm)
  change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = u.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 at same
  have place : s.pc = u.pc := cancel_offset (cancel_offset (cancel_offset (cancel_offset (cancel_offset (same)))))
  cases s; cases u; dsimp only at place; cases place
  rfl

end Discv5.PacketEncode.ARM64
