import ImportedProofs.Discv5PacketEncode.Race
import ImportedProofs.Discv5PacketEncode.RISCV64ChildLoans
import ImportedProofs.Discv5PacketEncode.RISCV64ParentData

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Reseed.RISCV64 (PeerWrite)
open Discv5.Bucket.RISCV64 (savedGpr)

open Discv5.PacketSeal.RISCV64 (maskBound sealBound)


def ChildKey.Isolated (l : Layout) (f : Discv5.PacketEncode.Frame) (text : Address → Prop) :
    ChildKey → Prop
  | .none => True
  | .copy _ d r n _ _ =>
      Authorized (packetScope l f text) (copyEvent d r n)
  | .sequence d n _ _ =>
      Authorized (packetScope l f text) (sequenceEvent d n)

theorem ChildKey.Permitted.isolated {key : ChildKey} (ok : key.Permitted l f text) :
    key.Isolated l f text := by
  cases key with
  | none => trivial
  | copy => exact ok.1.event_safe
  | sequence => exact ok.1.event_safe

def PublicationTrace.CiphersSafe (l : Layout) (f : Discv5.PacketEncode.Frame)
    (text : Address → Prop) (tr : PublicationTrace) : Prop :=
  (∀ group ∈ cipherObservations tr.mask, ∀ e ∈ group,
    Authorized (packetScope l f text) (Crypto.RISCV64.memoryEvent e)) ∧
  ∀ events block, tr.body = some (events,block) →
    ∀ group ∈ cipherObservations events, ∀ e ∈ group,
      Authorized (packetScope l f text) (Crypto.RISCV64.memoryEvent e)

def History.ChildrenSafe (l : Layout) (f : Discv5.PacketEncode.Frame)
    (text : Address → Prop) : History → Prop
  | .failed _ => True
  | .written tr =>
    (∀ b ∈ tr.clear, b.childKey.Isolated l f text) ∧
    tr.plain.childKey.Isolated l f text ∧ tr.wire.iv.childKey.Isolated l f text ∧
    tr.wire.header.childKey.Isolated l f text ∧
    (∀ events block, tr.wire.body = some (events,block) →
      block.childKey.Isolated l f text) ∧ tr.wire.CiphersSafe l f text

def History.RaceFree (l : Layout) (f : Discv5.PacketEncode.Frame)
    (text : Address → Prop) (initial : LocalTrace) (tr : History) : Prop :=
  Authorized (packetScope l f text) (localEvent text (fun _ => False)) ∧
  (∀ e ∈ tr.operands initial, Authorized (packetScope l f text) e.event) ∧
  tr.ChildrenSafe l f text

variable {peer : Nat → Option (PeerWrite (translation p (packetScope l f text).protected (packetScope l f text).exclusive) p.ordinary)} {tick : Nat} {t : Discv5.LogDistance.RISCV64.Machine}

theorem Execution.race_free {tr}
    (entry : Entry linked p base l f i text s)
    (run : Execution linked p base l f i text peer tick s tr t) :
    tr.RaceFree l f text (checkTrace linked p base l s i) := by
  refine ⟨text_safe _ _ _,fun e h => (run.parent_safe entry e h).event_safe,?_⟩
  have rights := run.loans entry
  cases tr with
  | failed => trivial
  | written tr =>
    obtain ⟨clear,plain,iv,head,tail⟩ := rights
    refine ⟨fun b h => (clear b h).isolated,plain.isolated,iv.isolated,head.isolated,
      fun events block someBody => (tail events block someBody).isolated,?_,?_⟩
    · obtain ⟨_,_,_,_,_,_,_,_,_,wire,_⟩ := run
      obtain ⟨_,_,_,_,mask,_⟩ := wire
      obtain ⟨_,_,_,_,_,_,_,access,_⟩ := mask
      exact access
    · intro events block body
      obtain ⟨_,_,_,_,_,_,_,_,_,wire,_⟩ := run
      obtain ⟨_,_,_,_,_,_,_,_,rest⟩ := wire
      rcases rest with ⟨_,empty,_⟩ | ⟨_,_,_,_,someBody,gcm,_⟩
      · rw [empty] at body; cases body
      · obtain ⟨_,_,_,_,_,_,_,access,_⟩ := gcm
        have same := (Prod.mk.inj (Option.some.inj (body.symm.trans someBody))).1
        rw [same]
        exact access

end Discv5.PacketEncode.RISCV64
