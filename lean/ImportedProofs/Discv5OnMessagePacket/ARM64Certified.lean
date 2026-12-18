import ImportedProofs.Discv5OnMessagePacket.ARM64Ledger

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

theorem session_segment {ys}
      (entry : SessionFind.ARM64.Entry s)
      (path : SessionFind.ARM64.Completed s t ys)
      (limit : ys.length ≤ 121113)
      (safe : ∀ e ∈ ys, SessionFind.ARM64.Granted s e) :
    Segment c i [.session] s t := by
  refine Block.single (.session path) (.session entry path limit safe) ?_
  intro e v other
  cases other with
  | session alt =>
    obtain ⟨rfl,rfl⟩ := alt.1.unique path.1 alt.2.1 path.2.1
    exact ⟨rfl,rfl⟩

theorem decrypt_segment {ys k}
      (layout : MessageDecrypt.ARM64.ImageLayout
        (MessageDecrypt.ARM64.imageAt (childPC initial.pc (targetChild .decrypt))
        c.decryptCopy c.gcm c.decryptCalls)
        (sitePC initial.pc (resumeSite .decrypt)))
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
    Segment c i [(.decrypt k)] s t := by
  refine Block.single (.decrypt path ret) (.decrypt call entry path ret limit safe) ?_
  intro e v other
  cases other with
  | decrypt alt back =>
    obtain ⟨rfl,rfl⟩ := MessageDecrypt.ARM64.returned_unique layout alt path back ret
    exact ⟨rfl,rfl⟩

theorem scan_segment {ys} {pass : Pass}
      (entry : ChallengeFind.ARM64.Entry s)
      (path : ChallengeFind.ARM64.Completed s t ys)
      (limit : ys.length ≤ 15519)
      (safe : ∀ e ∈ ys, ChallengeFind.ARM64.Granted s e) :
    Segment c i [(.scan pass)] s t := by
  refine Block.single (.scan path) (.scan entry path limit safe) ?_
  intro e v other
  cases other with
  | scan alt =>
    obtain ⟨rfl,rfl⟩ := alt.1.unique path.1 alt.2.1 path.2.1
    exact ⟨rfl,rfl⟩

theorem create_segment {ys j}
      (entry : ChallengeNew.ARM64.Entry s c.sha c.randomCalls)
      (path : ChallengeNew.ARM64.Completed s t ys)
      (safe : ∀ e ∈ ys, CallAccess (ChallengeNew.ARM64.scope s c.sha)
        (observedAccessEvent e)) :
    Segment c i [(.create j)] s t := by
  refine Block.single (.create path) (.create entry path (ChallengeNew.ARM64.measured_cost entry path) safe) ?_
  intro e v other
  cases other with
  | create alt =>
    obtain ⟨rfl,rfl⟩ := alt.unique path
    exact ⟨rfl,rfl⟩

theorem send_segment {ys j issue}
      (entry : SendWhoareyou.ARM64.Entry s c.sendCopy c.ctr c.queue c.sendCalls (outgoing i j issue) i.capacity)
      (path : SendWhoareyou.ARM64.Serial s t c.sendCopy c.ctr c.queue c.sendCalls ys)
      (limit : ys.length ≤ SendWhoareyou.ARM64.stepBound)
      (safe : ∀ (env : BorrowEnvironment
        (SendWhoareyou.ARM64.scope s c.sendCopy c.ctr c.queue c.sendCalls) (fun _ => True)) out events,
        SendWhoareyou.ARM64.Interleaved (SendWhoareyou.ARM64.LinkedImages s c.sendCopy c.ctr c.queue c.sendCalls) env 0 s events out →
        ∀ event ∈ events, CallAccess (SendWhoareyou.ARM64.scope s c.sendCopy c.ctr c.queue c.sendCalls)
          (observedAccessEvent event)) :
    Segment c i [(.send j issue)] s t := by
  refine Block.single (.send path) (.send entry path limit safe) ?_
  intro e v other
  cases other with
  | send alt =>
    obtain ⟨_,_,_,_,unique⟩ :=
      ARM64.discv5_send_whoareyou.equal.termination _ _ _ _ _ _ _ entry
    obtain ⟨rfl,rfl⟩ := unique _ _ path
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

end Discv5.OnMessagePacket.ARM64
