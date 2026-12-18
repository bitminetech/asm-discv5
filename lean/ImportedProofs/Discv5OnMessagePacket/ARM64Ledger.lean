import ImportedProofs.Discv5OnMessagePacket.ARM64Stream
import ImportedProofs.Discv5OnMessagePacket.Block
import Proofs.Discv5OnMessagePacketARM64Unique

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open RequestDispatch (Chain)
open Crypto.ARM64.Imported (InstructionObservation)
open PacketEncode.ARM64 (fixedRegs)
open Crypto.Baseline Crypto.ARM64.Imported Crypto.AES128CTR.ARM64

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

inductive Audit (c : Driver l code d b initial) (i : Input) :
    Part Access → State → Event → State → Prop where
  | native {s t ops} (path : Replay initial.pc (continuation initial) s ops t) :
      Audit c i (.native ops) s (.native ops) t
  | session {s t ys}
      (entry : SessionFind.ARM64.Entry s)
      (path : SessionFind.ARM64.Completed s t ys)
      (limit : ys.length ≤ 121113)
      (safe : ∀ e ∈ ys, SessionFind.ARM64.Granted s e) :
      Audit c i .session s (.session ys) t
  | decrypt {s t ys k}
      (call : AtChild initial.pc l (located l i) .decrypt s)
      (entry : MessageDecrypt.ARM64.Entry (childPC initial.pc (targetChild .decrypt)) c.decryptCopy c.gcm c.decryptCalls s
        (packetList i c.offset) i.header (i.readKey k) 1304)
      (path : Crypto.ARM64.Linked.LinkedExecution
        (MessageDecrypt.ARM64.imageAt (childPC initial.pc (targetChild .decrypt))
          c.decryptCopy c.gcm c.decryptCalls) s ys t)
      (ret : t.pc = sitePC initial.pc (resumeSite .decrypt))
      (limit : ys.length ≤ MessageDecrypt.ARM64.openBudget i.packet i.header)
      (safe : ∀ e ∈ ys, CallAccess
        (MessageDecrypt.ARM64.parentScope (childPC initial.pc (targetChild .decrypt)) c.decryptCopy c.gcm s 1304 1304)
        (observedAccessEvent e)) :
      Audit c i (.decrypt k) s (.decrypt ys) t
  | dispatch {s t ys j}
      (entry : HandleMessage.ARM64.Boundary (c.handler j s) (plaintext i j) 24)
      (path : HandleMessage.ARM64.Execution (c.handler j s) (plaintext i j) 24 ys t)
      (limit : HandleMessage.ARM64.Budget (c.handler j s) (HandleMessage.ARM64.parts s l 24
        (HandleMessage.messageBody (plaintext i j)) (HandleMessage.reference (plaintext i j).data.toList))
        (ys.map HandleMessage.ARM64.Event.steps).sum)
      (safe : HandleMessage.ARM64.Protected (c.handler j s) (plaintext i j) 24 ys t)
      (settled : HandleMessage.ARM64.Settlement (c.handler j s) (plaintext i j) 24 ys t) :
      Audit c i (.dispatch j) s (.dispatch ys) t
  | scan {s t ys} {pass : Pass}
      (entry : ChallengeFind.ARM64.Entry s)
      (path : ChallengeFind.ARM64.Completed s t ys)
      (limit : ys.length ≤ 15519)
      (safe : ∀ e ∈ ys, ChallengeFind.ARM64.Granted s e) :
      Audit c i (.scan pass) s (.scan ys) t
  | create {s t ys j}
      (entry : ChallengeNew.ARM64.Entry s c.sha c.randomCalls)
      (path : ChallengeNew.ARM64.Completed s t ys)
      (limit : ys.length = ChallengeNew.ARM64.allowance c.sha c.randomCalls (ChallengeNew.ARM64.geometry s))
      (safe : ∀ e ∈ ys, CallAccess (ChallengeNew.ARM64.scope s c.sha)
        (observedAccessEvent e)) :
      Audit c i (.create j) s (.create ys) t
  | send {s t ys j issue}
      (entry : SendWhoareyou.ARM64.Entry s c.sendCopy c.ctr c.queue c.sendCalls (outgoing i j issue) i.capacity)
      (path : SendWhoareyou.ARM64.Serial s t c.sendCopy c.ctr c.queue c.sendCalls ys)
      (limit : ys.length ≤ SendWhoareyou.ARM64.stepBound)
      (safe : ∀ (env : BorrowEnvironment
        (SendWhoareyou.ARM64.scope s c.sendCopy c.ctr c.queue c.sendCalls) (fun _ => True)) out events,
        SendWhoareyou.ARM64.Interleaved (SendWhoareyou.ARM64.LinkedImages s c.sendCopy c.ctr c.queue c.sendCalls) env 0 s events out →
        ∀ event ∈ events, CallAccess (SendWhoareyou.ARM64.scope s c.sendCopy c.ctr c.queue c.sendCalls)
          (observedAccessEvent event)) :
      Audit c i (.send j issue) s (.send ys) t

abbrev Segment (c : Driver l code d b initial) (i : Input) := Block (Step c i) (Audit c i)
abbrev Done (c : Driver l code d b initial) (i : Input) := Complete (Step c i) (Audit c i)

theorem native_segment {ops} (path : Replay initial.pc (continuation initial) s ops t) :
    Segment c i [.native ops] s t := by
  refine Block.single (.native path rfl) (.native path) ?_
  intro e v other
  cases other with
  | native alt len =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    exact ⟨rfl,rfl⟩

end Discv5.OnMessagePacket.ARM64
