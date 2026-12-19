import ImportedProofs.Discv5OnMessagePacket.RISCV64OpenUnique
import ImportedProofs.Discv5OnHandshake.RISCV64Tables

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

private theorem node_unique {base stop : Address} {s t u : Machine} {xs ys : List Access}
    (first : NodeAdd.RISCV64.Replay base stop s xs t) (second : NodeAdd.RISCV64.Replay base stop s ys u)
    (ret : t.regs.get? .PC = some stop) (ret' : u.regs.get? .PC = some stop) : t = u ∧ xs = ys := by
  induction first generalizing u ys with
  | done =>
    cases second with
    | done => exact ⟨rfl,rfl⟩
    | next running _ _ => exact False.elim (running ret)
  | next running step _ ih =>
    cases second with
    | done => exact False.elim (running ret')
    | next _ step' tail =>
      cases step.retired.deterministic step'.retired
      cases step.event_deterministic step'
      obtain ⟨rfl,rfl⟩ := ih tail ret ret'
      exact ⟨rfl,rfl⟩

theorem add_segment {s t ys q} {r : ENRDecode.CheckedRecord}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .add s)
      (work : q.work = l.scratch.base)
      (good : ENRDecode.reference 10240 i.record = .checked r)
      (entry : NodeAdd.RISCV64.Entry p s (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .add)) r.record)
      (path : NodeAdd.RISCV64.Completed (childPC (MessageDecrypt.RISCV64.handshakeAddress linked) (targetChild .add)) s t ys)
      (limit : ys.length ≤ OnAddNode.Target.riscv64.nodeSteps) :
    Segment c i [.child .add] s t := by
  refine Block.single (.add path) (.add call work good entry path limit) ?_
  intro e v other
  cases other with
  | add alt =>
    obtain ⟨rfl,rfl⟩ := node_unique alt.1 path.1 alt.2 path.2
    exact ⟨rfl,rfl⟩

theorem decrypt_segment {s t ys k q}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .openMessage s)
      (work : q.work = l.scratch.base)
      (selected : UsesKey i k)
      (proj : Projection p l c.openLayout s (c.openCPU s))
      (entry : MessageDecrypt.RISCV64.NativeEntry c.openLayout c.openRAM c.openCopy linked (c.openCPU s) s
        (packetList i c.offset) i.header (readKey k) 1304)
      (path : MessageDecrypt.RISCV64.WholeRun c.openLayout c.openRAM linked (c.openCPU s)
        (packetList i c.offset) i.header (readKey k) 1304 s (fun _ => none) 0 ys t)
      (limit : ∃ n ≤ MessageDecrypt.RISCV64.wrapperBudget (packetList i c.offset) i.header,
        MessageDecrypt.RISCV64.RetirementPath c.openLayout c.openRAM s
          (MessageDecrypt.RISCV64.peerSpan (fun _ => none) 0 n) t)
      (safe : MessageDecrypt.RISCV64.BoundedAccess
        (MessageDecrypt.RISCV64.parentScope linked (c.openCPU s) (packetList i c.offset) 1304) ys) :
    Segment c i [.child .openMessage] s t := by
  refine Block.single (.decrypt selected path) (.decrypt call work selected proj entry path limit safe) ?_
  intro e v other
  cases other with
  | decrypt used alt =>
    cases selected.unique used
    obtain ⟨rfl,rfl⟩ := alt.unique entry.caller path
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.RISCV64
