import ImportedProofs.Discv5PacketEncode.Race
import ImportedProofs.Discv5PacketEncode.X86_64ChildLoans
import ImportedProofs.Discv5PacketEncode.X86_64ParentData

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}


def ChildKey.Isolated (l : Layout) (f : Discv5.PacketEncode.Frame) (text : Address → Prop) :
    ChildKey → Prop
  | .none => True
  | .copy _ d r n sp _ =>
      Authorized (packetScope l f text) (copyEvent d r n) ∧
      Authorized (packetScope l f text) (Touch.data false sp 8).event
  | .sequence d n sp _ =>
      Authorized (packetScope l f text) (sequenceEvent d n) ∧
      Authorized (packetScope l f text) (Touch.data false sp 8).event

theorem ChildKey.Permitted.isolated {key : ChildKey} (ok : key.Permitted l f text) :
    key.Isolated l f text := by
  cases key with
  | none => trivial
  | copy => exact ⟨ok.1.event_safe,link_read ok.2⟩
  | sequence => exact ⟨ok.1.event_safe,link_read ok.2⟩

def PublicationTrace.CiphersSafe (l : Layout) (f : Discv5.PacketEncode.Frame)
    (text : Address → Prop) (tr : PublicationTrace) : Prop :=
  (∀ e ∈ tr.mask, ∀ act ∈ Crypto.AES128CTR.X86_64.wrapperSpecification.accesses e,
    Authorized (packetScope l f text) act) ∧
  ∀ events block, tr.body = some (events,block) →
    ∀ e ∈ events, ∀ act ∈ Crypto.AES128GCMAE.X86_64.specification.accesses e,
      Authorized (packetScope l f text) act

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
  (∀ e ∈ tr.operands f initial, Authorized (packetScope l f text) e.event) ∧
  tr.ChildrenSafe l f text

variable {peer : Peer (packetScope l f text)} {tick : Nat} {t : Cpu}

theorem Execution.race_free {tr}
    (entry : Entry p calls g auth l f i text s)
    (run : Execution p calls g auth l f i text peer tick s tr t) :
    tr.RaceFree l f text (checkTrace l s i) := by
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
      obtain ⟨_,_,_,_,_,_,access,_⟩ := mask
      exact fun e h q hq => authorized (access e h q hq).1
    · intro events block body
      obtain ⟨_,_,_,_,_,_,_,_,_,wire,_⟩ := run
      obtain ⟨_,_,_,_,_,_,_,_,rest⟩ := wire
      rcases rest with ⟨_,empty,_⟩ | ⟨_,_,_,_,someBody,gcm,_⟩
      · rw [empty] at body; cases body
      · obtain ⟨_,_,_,_,_,_,access,_⟩ := gcm
        have same := (Prod.mk.inj (Option.some.inj (body.symm.trans someBody))).1
        rw [same]
        exact fun e h q hq => authorized (access e h q hq).1

end Discv5.PacketEncode.X86_64
