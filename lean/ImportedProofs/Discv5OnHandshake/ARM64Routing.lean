import ImportedProofs.Discv5OnMessagePacket.ARM64OpenUnique
import ImportedProofs.Discv5OnHandshake.ARM64Tables

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}

private theorem nested : NodeAdd.ARM64.CheckedChildren :=
  ⟨ARM64.discv5_enr_endpoint.equal, ARM64.discv5_equal.equal,
    ARM64.discv5_node_find.equal, ARM64.discv5_ip_fits.equal,
    ARM64.discv5_bucket.equal, ARM64.discv5_node_count.equal,
    ARM64.discv5_zero.equal, ARM64.discv5_copy.equal⟩

theorem add_segment {s t ys q} {r : ENRDecode.CheckedRecord}
      (call : AtChild initial.pc l q .add s)
      (work : q.work = l.scratch.base)
      (good : ENRDecode.reference 10240 i.record = .checked r)
      (entry : NodeAdd.ARM64.Entry s r.record)
      (path : NodeAdd.ARM64.Completed s t ys)
      (limit : ys.length ≤ OnAddNode.Target.arm64.nodeSteps) :
    Segment c i [.child .add] s t := by
  refine Block.single (.add path) (.add call work good entry path limit) ?_
  intro e v other
  cases other with
  | add alt =>
    obtain ⟨rfl,rfl⟩ := NodeAdd.ARM64.Replay.unique entry nested alt.1 alt.2.1 path.1 path.2.1
    exact ⟨rfl,rfl⟩

theorem decrypt_segment {s t ys k q}
      (layout : MessageDecrypt.ARM64.ImageLayout
        (MessageDecrypt.ARM64.imageAt (childPC initial.pc (targetChild .openMessage))
        c.decryptCopy c.gcm c.decryptCalls)
        (sitePC initial.pc (resumeSite .openMessage)))
      (call : AtChild initial.pc l q .openMessage s)
      (work : q.work = l.scratch.base)
      (selected : UsesKey i k)
      (entry : MessageDecrypt.ARM64.Entry (childPC initial.pc (targetChild .openMessage)) c.decryptCopy c.gcm c.decryptCalls s
        (packetList i c.offset) i.header (readKey k) 1304)
      (path : Crypto.ARM64.Linked.LinkedExecution
        (MessageDecrypt.ARM64.imageAt (childPC initial.pc (targetChild .openMessage))
          c.decryptCopy c.gcm c.decryptCalls) s ys t)
      (ret : t.pc = sitePC initial.pc (resumeSite .openMessage))
      (limit : ys.length ≤ MessageDecrypt.ARM64.openBudget i.packet i.header)
      (safe : ∀ e ∈ ys, CallAccess
        (MessageDecrypt.ARM64.parentScope (childPC initial.pc (targetChild .openMessage)) c.decryptCopy c.gcm s 1304 1304)
        (observedAccessEvent e)) :
    Segment c i [.child .openMessage] s t := by
  refine Block.single (.decrypt path ret) (.decrypt call work selected entry path ret limit safe) ?_
  intro e v other
  cases other with
  | decrypt alt back =>
    obtain ⟨rfl,rfl⟩ := MessageDecrypt.ARM64.returned_unique layout alt path back ret
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.ARM64
