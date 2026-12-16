import ImportedProofs.Discv5PacketEncode.ARM64HeaderCalls
import ImportedProofs.Discv5PacketEncode.ARM64HeaderFork
import ImportedProofs.Discv5PacketEncode.ARM64HeaderStores

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

variable {j next : HeaderPoint} {xs ys : List UInt8}

structure HeaderHost (base : Address) (p : Children) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (text : Address → Prop) (s : State) : Prop where
  site : InlineSite base l f text s
  copy : CopyHost base p s text
  sequence : SequenceRights base p s l text
  recordRead : ∀ n : Nat, n = 208 ∨ n = 216 → s.mem.canRead (l.head + BitVec.ofNat 64 n) 8 = true
  sequenceRead : s.mem.canRead (l.head+88#64) 8 = true
  literal : Crypto.Baseline.Region.Valid ⟨base + protocolOffset,6⟩
  mapped : ∀ q, Region.Contains ⟨base + protocolOffset,6⟩ q → text q
  bytes : Bytes s.mem (base + protocolOffset) [100,105,115,99,118,53]

theorem header_next (copy : Equal Copy.ARM64.requirements)
    (store : Equal StoreBE.ARM64.requirements)
    (w : Workspace l f i text) (ok : prepare i = .ok a)
    (rel : Relocations base p calls)
    (host : HeaderHost base p l f text s)
    (start : HeaderAt base calls l f i a j xs s) (step : HeaderStep l i a j xs next ys) :
    HeaderMove base p calls l f i a text j s next ys := by
  have sizes := buffer_sizes w.valid ok
  have rights (k : Field) :=
    copy_rights w host.copy start.sp host.site.rights (CopyRegions.field w k)
  cases step with
  | iv pos =>
    exact header_field .iv copy rel w sizes start trivial pos (rights _)
  | protocol pos =>
    have zones := CopyRegions.literal w host.mapped
    have apart : Crypto.Baseline.Region.Disjoint ⟨base + protocolOffset,6⟩ l.output :=
      fun q h => zones.apart q h.1 h.2
    exact header_protocol start copy w rel host.literal apart host.bytes pos
      (copy_rights w host.copy start.sp host.site.rights zones)
  | version pos =>
    exact header_version start w rel host.site pos
  | nonce pos =>
    exact header_field .nonce copy rel w sizes start trivial pos (rights _)
  | width pos =>
    exact header_width start w rel host.site ok pos
  | regular use =>
    exact header_regular start w rel use
  | challenge use =>
    exact header_challenge start w rel use
  | sender use pos =>
    exact header_field .sender copy rel w sizes start use pos (rights _)
  | message use =>
    exact header_message start w rel use
  | handshake use =>
    exact header_handshake start w rel use
  | authWidths pos =>
    exact header_authWidths start w rel host.site pos
  | signature use pos =>
    exact header_field .signature copy rel w sizes start use pos (rights _)
  | ephemeral use pos =>
    exact header_field .ephemeral copy rel w sizes start use pos (rights _)
  | record use pos =>
    exact header_record start copy w use rel host.recordRead pos
      (copy_rights w host.copy start.sp host.site.rights (CopyRegions.record w))
  | skip =>
    exact header_skip start w rel
  | idNonce use pos =>
    exact header_field .idNonce copy rel w sizes start use pos (rights _)
  | sequence use pos =>
    exact header_sequence start store rel host.sequenceRead use w host.sequence pos

end Discv5.PacketEncode.ARM64
