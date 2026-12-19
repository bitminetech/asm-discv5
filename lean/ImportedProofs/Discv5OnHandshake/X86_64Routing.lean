import ImportedProofs.Discv5OnMessagePacket.X86_64OpenUnique
import ImportedProofs.Discv5OnHandshake.X86_64Tables

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

theorem add_segment {s t ys q g} {r : ENRDecode.CheckedRecord}
      (call : AtChild initial.rip l q .add s)
      (work : q.work = l.scratch.base)
      (good : ENRDecode.reference 10240 i.record = .checked r)
      (entry : NodeAdd.X86_64.Entry g s r.record)
      (path : NodeAdd.X86_64.Completed s t ys)
      (limit : ys.length ≤ OnAddNode.Target.x86_64.nodeSteps) :
    Segment c i [.child .add] s t := by
  refine Block.single (.add path) (.add call work good entry path limit) ?_
  intro e v other
  cases other with
  | add alt =>
    obtain ⟨rfl,rfl⟩ := NodeAdd.X86_64.Replay.completed_unique alt.1 path.1 alt.2 path.2
    exact ⟨rfl,rfl⟩

theorem decrypt_segment {s t ys k q}
      (layout : MessageDecrypt.X86_64.ImageLayout
        (MessageDecrypt.X86_64.fullFamily (childPC initial.rip (targetChild .openMessage))
        c.decryptCopy c.gcm c.copyWord c.gcmWord)
        (sitePC initial.rip (resumeSite .openMessage)))
      (call : AtChild initial.rip l q .openMessage s)
      (work : q.work = l.scratch.base)
      (selected : UsesKey i k)
      (entry : MessageDecrypt.X86_64.Entry (childPC initial.rip (targetChild .openMessage)) c.decryptCopy c.gcm c.copyWord c.gcmWord c.openAuthority s
        (packetList i c.offset) i.header (readKey k) 1304)
      (path : Crypto.X86_64.Linked.LinkedReplay
        (MessageDecrypt.X86_64.fullFamily (childPC initial.rip (targetChild .openMessage))
          c.decryptCopy c.gcm c.copyWord c.gcmWord) c.openAuthority s ys t)
      (ret : t.rip = sitePC initial.rip (resumeSite .openMessage))
      (limit : ys.length ≤ MessageDecrypt.X86_64.openBudget i.packet i.header)
      (safe : ∀ e ∈ ys, CallAccess
        (MessageDecrypt.X86_64.parentScope (childPC initial.rip (targetChild .openMessage)) c.decryptCopy c.gcm s (packetList i c.offset) 1304)
        (ReportedAccess e.1 e.2.1 e.2.2)) :
    Segment c i [.child .openMessage] s t := by
  refine Block.single (.decrypt path ret) (.decrypt call work selected entry path ret limit safe) ?_
  intro e v other
  cases other with
  | decrypt alt back =>
    obtain ⟨rfl,rfl⟩ := MessageDecrypt.X86_64.returned_unique layout alt path back ret
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.X86_64
