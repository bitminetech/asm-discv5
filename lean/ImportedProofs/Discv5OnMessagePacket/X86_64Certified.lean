import ImportedProofs.Discv5OnMessagePacket.X86_64Ledger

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

theorem session_segment {ys}
      (entry : SessionFind.X86_64.Entry c.findAuthority s)
      (path : SessionFind.X86_64.Completed s t ys)
      (limit : ys.length ≤ 155414)
      (safe : ∀ e ∈ ys, SessionFind.X86_64.Granted c.findAuthority s e) :
    Segment c i [.session] s t := by
  refine Block.single (.session path) (.session entry path limit safe) ?_
  intro e v other
  cases other with
  | session alt =>
    obtain ⟨_,_,_,_,unique,_⟩ :=
      X86_64.discv5_session_find.equal.termination _ _ entry
    obtain ⟨rfl,rfl⟩ := unique _ _ path
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

theorem decrypt_segment {ys k}
      (layout : MessageDecrypt.X86_64.ImageLayout
        (MessageDecrypt.X86_64.fullFamily (childPC initial.rip (targetChild .decrypt))
        c.decryptCopy c.gcm c.copyWord c.gcmWord)
        (sitePC initial.rip (resumeSite .decrypt)))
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
    Segment c i [(.decrypt k)] s t := by
  refine Block.single (.decrypt path ret) (.decrypt call entry path ret limit safe) ?_
  intro e v other
  cases other with
  | decrypt alt back =>
    obtain ⟨rfl,rfl⟩ := MessageDecrypt.X86_64.returned_unique layout alt path back ret
    exact ⟨rfl,rfl⟩

theorem scan_segment {ys} {pass : Pass}
      (entry : ChallengeFind.X86_64.Entry c.scanAuthority s)
      (path : ChallengeFind.X86_64.Completed s t ys)
      (limit : ys.length ≤ 19998)
      (safe : ∀ e ∈ ys, ChallengeFind.X86_64.Granted c.scanAuthority s e) :
    Segment c i [(.scan pass)] s t := by
  refine Block.single (.scan path) (.scan entry path limit safe) ?_
  intro e v other
  cases other with
  | scan alt =>
    obtain ⟨_,_,_,_,unique,_⟩ :=
      X86_64.discv5_challenge_find.equal.termination _ _ entry
    obtain ⟨rfl,rfl⟩ := unique _ _ path
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

theorem create_segment {ys j}
      (entry : ChallengeNew.X86_64.Entry s c.sha c.shaWord c.mintAuthority)
      (path : ChallengeNew.X86_64.Completed s c.sha c.shaWord t ys)
      (safe : ∀ e ∈ ys, CallAccess (ChallengeNew.X86_64.scope s c.sha)
        (ChallengeNew.X86_64.publicAccess e)) :
    Segment c i [(.create j)] s t := by
  refine Block.single (.create path) (.create entry path (ChallengeNew.X86_64.measured_cost entry path) safe) ?_
  intro e v other
  cases other with
  | create alt =>
    obtain ⟨rfl,rfl⟩ := alt.unique entry path
    exact ⟨rfl,rfl⟩

theorem send_segment {ys j issue}
      (links : SendWhoareyou.X86_64.LinkedTexts c.sender)
      (entry : SendWhoareyou.X86_64.Entry c.sender c.sendAuthority i.capacity s (outgoing i j issue))
      (path : SendWhoareyou.X86_64.Serial c.sender i.capacity s t ys)
      (limit : ys.length ≤ SendWhoareyou.X86_64.bound)
      (safe : ∀ e ∈ ys, CallAccess (c.sender.scope s i.capacity) e.accesses) :
    Segment c i [(.send j issue)] s t := by
  refine Block.single (.send path) (.send entry path limit safe) ?_
  intro e v other
  cases other with
  | send alt =>
    obtain ⟨_,_,_,_,unique⟩ :=
      X86_64.discv5_send_whoareyou.equal.termination _ _ _ _ _ links entry
    obtain ⟨rfl,rfl⟩ := unique _ _ path
    obtain ⟨rfl,rfl⟩ := unique _ _ alt
    exact ⟨rfl,rfl⟩

end Discv5.OnMessagePacket.X86_64
