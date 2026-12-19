import ImportedProofs.Discv5OnAddNode.RISCV64RoutingTrace
import ImportedProofs.Discv5OnHandshake.RISCV64Comparability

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

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {e f : Event}

theorem probe_trace (same : Comparable c c' i j)
    (seen : Both c c' i j (.child .probe) s s')
    (first : Audit c i (.child .probe) s e t) (second : Audit c' j (.child .probe) s' f t') :
    e = f := by
  cases first with
  | probe _ _ _ entry path _ _ =>
  cases second with
  | probe _ _ _ entry' path' _ _ =>
    have eq := (_root_.RISCV64.discv5_challenge_find.equal.publicTrace _ _ _ _ _ _ _ _ _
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
    have eq := (_root_.RISCV64.discv5_node_find.equal.publicTrace _ _ _ _ _ _ _ _ _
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
    rw [NodeAdd.RISCV64.completed_public_trace
      (fun _ _ _ _ h _ frame loans => NodeAdd.RISCV64.fits_boundary h frame loans)
      (fun _ _ _ _ => NodeAdd.RISCV64.count_platform) _ _ _ _ _ _ _ _ _ _ _ entry entry' pub path path']

end Discv5.OnHandshake.RISCV64
