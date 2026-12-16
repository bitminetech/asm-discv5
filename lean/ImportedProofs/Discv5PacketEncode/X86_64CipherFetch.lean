import ImportedProofs.Discv5PacketEncode.X86_64HeaderFetch
import ImportedProofs.Discv5PacketEncode.X86_64PublicationData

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


private theorem empty_path {t : Cpu} (run : Path base s [] t) : s = t := by
  cases run
  rfl

private theorem cancel_offset {v w d : Address}
    (same : v + d = w + d) : v = w := by
  have sub := congrArg (fun n => n - d) same
  simpa only [BitVec.add_sub_cancel] using sub

private theorem call_target {d dest ret : Address}
    (path : Path base s [(s,⟨.call (.rel d),5⟩)] (dispatchTo s dest ret)) :
    s.rip + 5#64 + d = dest := by
  cases path with
  | more _ live _ rest =>
    have effect := empty_path rest
    change (if s.stopped then s else
      if canonical (s.rip + 5#64 + d) then _ else _) = dispatchTo s dest ret at effect
    simp only [Cpu.stopped,live,Option.isSome_none,Bool.false_eq_true,if_false] at effect
    split at effect
    · exact congrArg Cpu.rip effect
    · have bad := congrArg Cpu.ms effect
      change _ = s.ms at bad
      simp [Cpu.halt,live] at bad
variable {peer peer' : Peer (packetScope l f text)} {tick tick' : Nat}
    {t u v : Cpu} {i' : Input} {a' : Authdata}

theorem MaskExecution.fetches_eq {events events'}
    (left : MaskExecution base p auth l f i a text peer tick s events t)
    (right : MaskExecution base p auth l f i' a' text peer' tick' u events' v) :
    fetches (ctrTrace s ++ [(ctrArgs s,⟨.call (.rel (Transfer.ctr.disp base p)),5⟩)]) =
      fetches (ctrTrace u ++ [(ctrArgs u,⟨.call (.rel (Transfer.ctr.disp base p)),5⟩)]) := by
  obtain ⟨_,one,_⟩ := left
  obtain ⟨_,two,_⟩ := right
  have same := cancel_offset ((call_target one).trans (call_target two).symm)
  change s.rip + 3#64 + 3#64 + 4#64 + 8#64 + 5#64 = u.rip + 3#64 + 3#64 + 4#64 + 8#64 + 5#64 at same
  have place : s.rip = u.rip := cancel_offset (cancel_offset (cancel_offset (cancel_offset (cancel_offset (same)))))
  cases s; cases u; dsimp only at place; cases place
  rfl

theorem SealExecution.fetches_eq {events events'}
    (left : SealExecution base p auth l f i a text peer tick s events t)
    (right : SealExecution base p auth l f i' a' text peer' tick' u events' v) :
    fetches (gcmTrace s ++ [(gcmArgs s,⟨.call (.rel (Transfer.gcm.disp base p)),5⟩)]) =
      fetches (gcmTrace u ++ [(gcmArgs u,⟨.call (.rel (Transfer.gcm.disp base p)),5⟩)]) := by
  obtain ⟨_,one,_⟩ := left
  obtain ⟨_,two,_⟩ := right
  have same := cancel_offset ((call_target one).trans (call_target two).symm)
  change s.rip + 3#64 + 4#64 + 3#64 + 7#64 + 8#64 + 5#64 = u.rip + 3#64 + 4#64 + 3#64 + 7#64 + 8#64 + 5#64 at same
  have place : s.rip = u.rip := cancel_offset (cancel_offset (cancel_offset (cancel_offset (cancel_offset (cancel_offset (same))))))
  cases s; cases u; dsimp only at place; cases place
  rfl

end Discv5.PacketEncode.X86_64
