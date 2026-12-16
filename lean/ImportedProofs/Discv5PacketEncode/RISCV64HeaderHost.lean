import ImportedProofs.Discv5PacketEncode.RISCV64HeaderCalls
import ImportedProofs.Discv5PacketEncode.RISCV64HeaderFork
import ImportedProofs.Discv5PacketEncode.RISCV64HeaderStores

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

variable {j next : HeaderPoint} {xs ys : List UInt8}

structure HeaderHost (linked : LinkedImage) (p : Placement) (base stop : Address) (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input)
    (text : Address → Prop) (s : Machine) : Prop where
  site : InlineSite linked p base stop l f text s
  fill : ∀ t, Filling s t → Ready linked p t base stop
  route : RouteReady linked p s base stop
  setup : ∀ t, Setup s t → Ready linked p t base stop
  recordReady : Ready linked p (recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount) base stop
  recordRead : ∀ t, Setup s t → ∀ n : Nat, n = 208 ∨ n = 216 →
    WordRead p t (l.head + BitVec.ofNat 64 n)
  sequenceRead : WordRead p (put s .nextPC (fallPC linked base 96)) (l.head+88#64)
  sequence : SequenceRights linked base p (sequenceArgs s base i.sequence.toBitVec) l text
  aligned : Sail.BitVec.access (sequencePC base) 0 = 0#1
  zca : (currentlyEnabled .Ext_Zca).run (put (sequenceArgs s base i.sequence.toBitVec) .nextPC (fallPC linked base 98)) =
    .ok true (put (sequenceArgs s base i.sequence.toBitVec) .nextPC (fallPC linked base 98))
  fields : ∀ k, CopyHost linked p base (setupField l base s k) l f text (fieldTransfer k)
  record : CopyHost linked p base (recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount) l f text .copyRecord
  protocol : CopyHost linked p base (protocolArgs s base) l f text .copyProtocol
  data : DataRights l f p.readable p.writable
  literal : Crypto.Baseline.Region.Valid ⟨base + BitVec.ofNat 64 protocolOffset,6⟩
  mapped : ∀ q, Region.Contains ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ q → text q
  bytes : Bytes (ramView p s) (base + BitVec.ofNat 64 protocolOffset) [100,105,115,99,118,53]

private theorem field_sp (k : Field) :
    (setupField l base s k).regs.get? .x2 = s.regs.get? .x2 := by
  cases k <;> simp [setupField,clearIV1,
    clearIV2,
    clearIVArgs,
    nonce1,
    nonce2,
    nonceArgs,
    sender1,
    senderArgs,
    signature1,
    signature2,
    signatureArgs,
    ephemeral1,
    ephemeralArgs,
    idNonce1,
    idNonceArgs,
    wireIV1,
    wireIV2,
    wireIVArgs,advanceData,read_put_other]

private theorem record_sp :
    (recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount).regs.get? .x2 = s.regs.get? .x2 := by
  simp [recordArgs,record2,record1,record0,advanceData,read_put_other]

private theorem protocol_sp :
    (protocolArgs s base).regs.get? .x2 = s.regs.get? .x2 := by
  simp [protocolArgs,addressReady,addressStep,advanceData,read_put_other]

theorem header_next (copy : Equal Copy.RISCV64.requirements)
    (store : Equal StoreBE.RISCV64.requirements)
    (w : Workspace l f i text) (ok : prepare i = .ok a)
    (host : HeaderHost linked p base stop l f i text s)
    (start : HeaderAt linked p base l f i a j xs s) (step : HeaderStep l i a j xs next ys) :
    HeaderMove linked p base stop l f i a text j s next ys := by
  have sizes := buffer_sizes w.valid ok
  have rights (k : Field) :=
    copy_rights w (host.fields k) host.site.unique
      ((field_sp k).trans start.sp) host.data (CopyRegions.field w k)
  cases step with
  | iv pos =>
    exact header_field .iv copy host.fill w sizes host.site.unique start trivial pos (rights _)
  | protocol pos =>
    have zones := CopyRegions.literal w host.mapped
    have apart : Crypto.Baseline.Region.Disjoint ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ l.output :=
      fun q h => zones.apart q h.1 h.2
    exact header_protocol start copy w host.fill host.literal apart host.bytes host.site.unique pos
      (copy_rights w host.protocol host.site.unique
      ((protocol_sp).trans start.sp) host.data zones)
  | version pos =>
    exact header_version start w host.site pos
  | nonce pos =>
    exact header_field .nonce copy host.fill w sizes host.site.unique start trivial pos (rights _)
  | width pos =>
    exact header_width start w host.site ok pos
  | regular use =>
    exact header_regular start w host.route use
  | challenge use =>
    exact header_challenge start w host.route use
  | sender use pos =>
    exact header_field .sender copy host.fill w sizes host.site.unique start use pos (rights _)
  | message use =>
    exact header_message start w host.route use
  | handshake use =>
    exact header_handshake start w host.route use
  | authWidths pos =>
    exact header_authWidths start w host.site pos
  | signature use pos =>
    exact header_field .signature copy host.fill w sizes host.site.unique start use pos (rights _)
  | ephemeral use pos =>
    exact header_field .ephemeral copy host.fill w sizes host.site.unique start use pos (rights _)
  | record use pos =>
    exact header_record start copy w use host.setup host.recordRead host.recordReady host.site.unique pos
      (copy_rights w host.record host.site.unique
      ((record_sp).trans start.sp) host.data (CopyRegions.record w))
  | skip =>
    exact header_skip start w host.route
  | idNonce use pos =>
    exact header_field .idNonce copy host.fill w sizes host.site.unique start use pos (rights _)
  | sequence use pos =>
    exact header_sequence start store host.fill host.sequenceRead use w host.site.unique host.sequence host.aligned host.zca pos

end Discv5.PacketEncode.RISCV64
