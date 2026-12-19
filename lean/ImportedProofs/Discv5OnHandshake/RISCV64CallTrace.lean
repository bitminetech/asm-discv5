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

theorem equal_trace (_same : Comparable c c' i j)
    (_seen : Both c c' i j (.child .equal) s s')
    (first : Audit c i (.child .equal) s e t) (second : Audit c' j (.child .equal) s' f t') :
    e = f := by
  cases first with
  | equal call work entry path _ =>
  cases second with
  | equal call' work' entry' path' _ =>
    rw [id_pair call call' work work' entry entry' path path']

theorem sender_trace (_same : Comparable c c' i j)
    (_seen : Both c c' i j (.child .sender) s s')
    (first : Audit c i (.child .sender) s e t) (second : Audit c' j (.child .sender) s' f t') :
    e = f := by
  cases first with
  | sender call work state path =>
  cases second with
  | sender call' work' state' path' =>
    rw [party_pair (side := .initiator) call call' work state work' state' path path']

theorem recipient_trace (_same : Comparable c c' i j)
    (_seen : Both c c' i j (.child .recipient) s s')
    (first : Audit c i (.child .recipient) s e t) (second : Audit c' j (.child .recipient) s' f t') :
    e = f := by
  cases first with
  | recipient call work state path =>
  cases second with
  | recipient call' work' state' path' =>
    rw [party_pair (side := .recipient) call call' work state work' state' path path']

theorem derive_trace (a : Boundary c i) (b : Boundary c' j) (same : Comparable c c' i j)
    (_seen : Both c c' i j (.child .derive) s s')
    (first : Audit c i (.child .derive) s e t) (second : Audit c' j (.child .derive) s' f t') :
    e = f := by
  cases first with
  | derive call work state slot signed _ path =>
  cases second with
  | derive call' work' state' slot' signed' _ path' =>
    cases Option.some.inj (signed.found.symm.trans (same.visible.selected.trans signed'.found))
    rw [← same.deployment.derive] at path'
    have pub := same.visible.derivation_public (Classical.choice a.decoded) (Classical.choice b.decoded) signed
    rw [key_pair call call' work state work' state' slot slot' pub path path']

end Discv5.OnHandshake.RISCV64
