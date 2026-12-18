import ImportedProofs.Discv5OnMessagePacket.X86_64Stream
import ImportedProofs.Discv5OnMessagePacket.Block
import Proofs.Discv5OnMessagePacketX86_64Unique

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)
open RequestDispatch (Chain)
open Crypto.X86_64 (byteView)
open PacketEncode.X86_64 (fixedRegs)
open Crypto.Baseline (CallAccess)
open Crypto.X86_64 (ReportedAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

inductive Audit (c : Driver auth l code d b initial) (i : Input) :
    Part Access → Cpu → Event → Cpu → Prop where
  | native {s t ops} (path : Replay initial.rip (continuation initial) s ops t) :
      Audit c i (.native ops) s (.native ops) t
  | session {s t ys}
      (entry : SessionFind.X86_64.Entry c.findAuthority s)
      (path : SessionFind.X86_64.Completed s t ys)
      (limit : ys.length ≤ 155414)
      (safe : ∀ e ∈ ys, SessionFind.X86_64.Granted c.findAuthority s e) :
      Audit c i .session s (.session ys) t
  | decrypt {s t ys k}
      (call : AtChild initial.rip l (located l i) .decrypt s)
      (entry : MessageDecrypt.X86_64.Entry (childPC initial.rip (targetChild .decrypt)) c.decryptCopy c.gcm c.copyWord c.gcmWord c.openAuthority s
        (packetList i c.offset) i.header (i.readKey k) 1304)
      (path : Crypto.X86_64.Linked.LinkedReplay
        (MessageDecrypt.X86_64.fullFamily (childPC initial.rip (targetChild .decrypt))
          c.decryptCopy c.gcm c.copyWord c.gcmWord) c.openAuthority s ys t)
      (ret : t.rip = sitePC initial.rip (resumeSite .decrypt))
      (limit : ys.length ≤ MessageDecrypt.X86_64.openBudget i.packet i.header)
      (safe : ∀ e ∈ ys, CallAccess
        (MessageDecrypt.X86_64.parentScope (childPC initial.rip (targetChild .decrypt)) c.decryptCopy c.gcm s (packetList i c.offset) 1304)
        (ReportedAccess e.1 e.2.1 e.2.2)) :
      Audit c i (.decrypt k) s (.decrypt ys) t
  | dispatch {s t ys j}
      (entry : HandleMessage.X86_64.Boundary (c.handler j s) (plaintext i j) 24)
      (path : HandleMessage.X86_64.Execution (c.handler j s) (plaintext i j) 24 ys t)
      (limit : HandleMessage.X86_64.Budget (c.handler j s) (HandleMessage.X86_64.parts s l 24
        (HandleMessage.messageBody (plaintext i j)) (HandleMessage.reference (plaintext i j).data.toList))
        (ys.map HandleMessage.X86_64.Event.steps).sum)
      (safe : HandleMessage.X86_64.Protected (c.handler j s) (plaintext i j) 24 ys t)
      (settled : HandleMessage.X86_64.Settlement (c.handler j s) (plaintext i j) 24 ys t) :
      Audit c i (.dispatch j) s (.dispatch ys) t
  | scan {s t ys} {pass : Pass}
      (entry : ChallengeFind.X86_64.Entry c.scanAuthority s)
      (path : ChallengeFind.X86_64.Completed s t ys)
      (limit : ys.length ≤ 19998)
      (safe : ∀ e ∈ ys, ChallengeFind.X86_64.Granted c.scanAuthority s e) :
      Audit c i (.scan pass) s (.scan ys) t
  | create {s t ys j}
      (entry : ChallengeNew.X86_64.Entry s c.sha c.shaWord c.mintAuthority)
      (path : ChallengeNew.X86_64.Completed s c.sha c.shaWord t ys)
      (limit : ys.length = ChallengeNew.X86_64.allowance c.sha c.shaWord (ChallengeNew.X86_64.geometry s))
      (safe : ∀ e ∈ ys, CallAccess (ChallengeNew.X86_64.scope s c.sha)
        (ChallengeNew.X86_64.publicAccess e)) :
      Audit c i (.create j) s (.create ys) t
  | send {s t ys j issue}
      (entry : SendWhoareyou.X86_64.Entry c.sender c.sendAuthority i.capacity s (outgoing i j issue))
      (path : SendWhoareyou.X86_64.Serial c.sender i.capacity s t ys)
      (limit : ys.length ≤ SendWhoareyou.X86_64.bound)
      (safe : ∀ e ∈ ys, CallAccess (c.sender.scope s i.capacity) e.accesses) :
      Audit c i (.send j issue) s (.send ys) t

abbrev Segment (c : Driver auth l code d b initial) (i : Input) := Block (Step c i) (Audit c i)
abbrev Done (c : Driver auth l code d b initial) (i : Input) := Complete (Step c i) (Audit c i)

theorem native_segment {ops} (path : Replay initial.rip (continuation initial) s ops t) :
    Segment c i [.native ops] s t := by
  refine Block.single (.native path rfl) (.native path) ?_
  intro e v other
  cases other with
  | native alt len =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    exact ⟨rfl,rfl⟩

end Discv5.OnMessagePacket.X86_64
