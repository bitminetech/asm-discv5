import ImportedProofs.Discv5PacketEncode.X86_64HeaderCalls
import ImportedProofs.Discv5PacketEncode.X86_64HeaderFork
import ImportedProofs.Discv5PacketEncode.X86_64HeaderStores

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

structure HeaderHost (base : Address) (p : Children) (g : Grants) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (text : Address → Prop) (s : Cpu) : Prop where
  site : InlineSite base g l f text
  copy : CopyHost base p g s text
  sequence : SequenceRights base p s text
  literal : Crypto.Baseline.Region.Valid ⟨base + BitVec.ofNat 64 protocolOffset,6⟩
  mapped : ∀ q, Region.Contains ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ q → text q
  bytes : Bytes (byteView s.mem) (base + BitVec.ofNat 64 protocolOffset) [100,105,115,99,118,53]

private theorem resume_inside (h : HeaderHost base p g l f text s) (k : Transfer) :
    Region.Contains ⟨base,extent⟩ (sitePC base k.resume) := by
  apply offset_in h.copy.code
  change offsets[k.resume.val]! < extent
  cases k <;> decide

theorem header_next (copy : Equal Copy.X86_64.requirements)
    (store : Equal StoreBE.X86_64.requirements)
    (w : Workspace l f i text) (ok : prepare i = .ok a)
    (rel : Relocations base p calls)
    (arch : f.isa = .x86_64) (canon : ∀ k, canonical (sitePC base k) = true)
    (host : HeaderHost base p g l f text s)
    (start : HeaderAt base calls l f i a j xs s) (step : HeaderStep l i a j xs next ys) :
    HeaderMove base p calls g l f i a text j s next ys := by
  have sizes := buffer_sizes w.valid ok
  have rights (k : Field) :=
    copy_rights w host.copy arch start.sp (resume_inside host (fieldTransfer k)) host.site.rights (CopyRegions.field w k)
  cases step with
  | iv pos =>
    exact header_field .iv copy rel w sizes arch start trivial pos (rights _)
  | protocol pos =>
    have zones := CopyRegions.literal w host.mapped
    have apart : Crypto.Baseline.Region.Disjoint ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ l.output :=
      fun q h => zones.apart q h.1 h.2
    exact header_protocol start copy w rel host.literal apart host.bytes arch pos
      (copy_rights w host.copy arch start.sp (resume_inside host .copyProtocol) host.site.rights zones)
  | version pos =>
    exact header_version start w arch rel host.site pos
  | nonce pos =>
    exact header_field .nonce copy rel w sizes arch start trivial pos (rights _)
  | width pos =>
    exact header_width start w arch rel host.site ok pos
  | regular use =>
    exact header_regular start w rel arch canon use
  | challenge use =>
    exact header_challenge start w rel arch canon use
  | sender use pos =>
    exact header_field .sender copy rel w sizes arch start use pos (rights _)
  | message use =>
    exact header_message start w rel arch canon use
  | handshake use =>
    exact header_handshake start w rel arch canon use
  | authWidths pos =>
    exact header_authWidths start w arch rel host.site pos
  | signature use pos =>
    exact header_field .signature copy rel w sizes arch start use pos (rights _)
  | ephemeral use pos =>
    exact header_field .ephemeral copy rel w sizes arch start use pos (rights _)
  | record use pos =>
    exact header_record start copy w use rel arch pos
      (copy_rights w host.copy arch start.sp (resume_inside host .copyRecord) host.site.rights (CopyRegions.record w))
  | skip =>
    exact header_skip start w rel arch canon
  | idNonce use pos =>
    exact header_field .idNonce copy rel w sizes arch start use pos (rights _)
  | sequence use pos =>
    exact header_sequence start store rel use w arch host.sequence pos

end Discv5.PacketEncode.X86_64
