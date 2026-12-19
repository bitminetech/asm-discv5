import ImportedProofs.Discv5OnAddNode.X86_64RoutingTrace
import ImportedProofs.Discv5OnHandshake.X86_64Comparability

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

variable {other s' t' : Cpu} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver auth l code d' b' other} {j : Input} {e f : Event}

theorem probe_trace (same : Comparable c c' i j)
    (seen : Both c c' i j (.child .probe) s s')
    (first : Audit c i (.child .probe) s e t) (second : Audit c' j (.child .probe) s' f t') :
    e = f := by
  cases first with
  | probe _ _ _ entry path _ _ =>
  cases second with
  | probe _ _ _ entry' path' _ _ =>
    have eq := (_root_.X86_64.discv5_challenge_find.equal.publicTrace _ _ _ _ _ _ _ _
      entry entry' (same.scan _ _ seen) path path').1
    rw [eq]

theorem node_trace (same : Comparable c c' i j)
    (seen : Both c c' i j (.child .node) s s')
    (first : Audit c i (.child .node) s e t) (second : Audit c' j (.child .node) s' f t') :
    e = f := by
  cases first with
  | node _ _ _ entry path _ _ =>
  cases second with
  | node _ _ _ entry' path' _ _ =>
    have eq := (_root_.X86_64.discv5_node_find.equal.publicTrace _ _ _ _ _ _ _ _
      entry entry' (same.node _ _ seen) path path').1
    rw [eq]

theorem put_trace (same : Comparable c c' i j)
    (seen : Both c c' i j (.child .put) s s')
    (first : Audit c i (.child .put) s e t) (second : Audit c' j (.child .put) s' f t') :
    e = f := by
  cases first with
  | put call work data entry path _ =>
  cases second with
  | put call' work' data' entry' path' _ =>
    rw [← same.deployment.start] at call' entry' path'
    rw [put_pair call call' work work' data data' (same.cache _ _ seen) entry entry' path path']

theorem add_trace (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j)
    (seen : Both c c' i j (.child .add) s s')
    (first : Audit c i (.child .add) s e t) (second : Audit c' j (.child .add) s' f t') :
    e = f := by
  cases first with
  | add _ _ good entry path _ =>
  cases second with
  | add _ _ good' entry' path' _ =>
    have wire := same.visible.record (Classical.choice a.decoded) (Classical.choice b.decoded)
    rw [← wire,good] at good'
    cases good'
    have pub := same.add _ _ _ seen good
    rw [NodeAdd.X86_64.public_completed_events entry entry' pub path path']

end Discv5.OnHandshake.X86_64
