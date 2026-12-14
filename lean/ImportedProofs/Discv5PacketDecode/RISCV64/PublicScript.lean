import ImportedProofs.Discv5PacketDecode.RISCV64.ScanBlock
import ImportedProofs.Discv5PacketDecode.RISCV64.CipherSetup

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (sameExec TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  ScheduledCopyPath ObservationGranted NativeEffects applyPeer fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement publicTrace)
open Discv5.Random.RISCV64 (CopyRegionGrant)
open Discv5.MessageDecrypt.RISCV64 (CopyResult)
open Crypto.ARM64.Imported (caller_region_read)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 18000
set_option maxHeartbeats 450000

open Discv5.Reseed.RISCV64 (SamePermission)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
  {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
  {placement : Placement}

open Crypto.AES128CTR.RISCV64 hiding constantRegion literalAddress Op
open Crypto.ChaCha20 (atByte)
open EthLibPacket.Networking.Discv5 (maskingKey)
open EthLibPacket.Cryptography.Aes (Block)
open Discv5.MessageDecrypt.RISCV64 (restoreRights noLogicalOutsideWrite)
open Crypto.Baseline (CallAccess)
open LeanRV64D
variable {iv : Block} {t : CPU}

open Discv5.ChallengeNew.RISCV64 (NativePrefix ScopedPrefix peer_native_effects history_footprint)

variable {plan : Timeline layout ordinary} {tick : Nat} {stop : Addr}
  {last final : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))} {ops : List instruction} {sites' : List Site}

variable {trace : List Observation} {more : List instruction} {u : CPU}

noncomputable section
open EthLibPacket.Networking.Discv5 (mask)

abbrev Script := List Observation

section
variable (linked : LinkedImage) (loc : Locations)

def badScript (packet : ByteList) : Script :=
  [wrapper linked loc .entry (invalidLengthSites linked packet.bytes.size)]

def ivScript (packet : ByteList) : Script :=
  [wrapper linked loc .entry (initialIVSites linked packet.bytes.size)] ++
  [.copy 68 (loc.input + BitVec.ofNat 64 packet.offset) loc.header 16]

def maskScript (packet : ByteList) (log : Script) : Script :=
  (log ++ [wrapper linked loc .frame (maskPreCopySites linked packet.bytes.size)]) ++
    [.copy 138 (loc.input + BitVec.ofNat 64 (packet.offset + 16))
      (loc.stack + 136#64) (maskInputValue packet.bytes).bytes.size]

def cipherScript (packet : ByteList) (node : NodeId) (log : Script) : Script :=
  (log ++ [wrapper linked loc .frame (ctrArgsSites linked)]) ++ [.cipher (cipherGroups linked loc packet node)]

def rejected (log : Script) : Script := log ++ [wrapper linked loc .frame rejectSites]

def appendHeader (loc : Locations) (log : Script) (site dst : Nat) (src : Addr) (n : Nat) : Script :=
  log ++ [.copy site src (loc.header + BitVec.ofNat 64 dst) n]

def envelopeScript (packet : ByteList) (plain : List UInt8) (flag : UInt8) (log : Script) :=
  appendHeader loc (log ++ [wrapper linked loc .clear noncePrelude]) 232 16 (loc.clear + 9#64) 12 ++
    [wrapper linked loc .clear (envelopeSites packet.bytes.size flag (authSize plain))]

def authScript (plain : List UInt8) (flag : UInt8) (log : Script) :=
  let first := appendHeader loc (log ++ [wrapper linked loc .frame associatedIvSites]) 314 552 loc.header 16
  let second := appendHeader loc (first ++ [wrapper linked loc .frame associatedDataSites])
    324 568 loc.clear (plain.take (23 + authSize plain)).length
  (second ++ [wrapper linked loc .frame recordInitSites]) ++
    [wrapper linked loc .frame (dispatchSites linked (dispatchSteps (flag.toBitVec.zeroExtend 64)))]

def moveScript (log : Script) (stage : AuthCopyStage) (dst off n : Nat) :=
  appendHeader loc (log ++ [wrapper linked loc .frame stage.block]) stage.stop dst
    (loc.auth + BitVec.ofNat 64 off) n

def messageScript (log : Script) (data : List UInt8) :=
  moveScript linked loc log .message 40 0 data.length ++ [wrapper linked loc .frame (finishSites .message)]

def whoScript (log : Script) (data : List UInt8) :=
  let copied := moveScript linked loc log .who 72 0 (data.take 16).length
  ((copied ++ [wrapper linked loc .frame sequenceSites]) ++ [.load (loc.auth + 16#64)]) ++
    [wrapper linked loc .frame ([sites6[8]] ++ finishSites .who)]

def fieldsScript (log : Script) (data : List UInt8) :=
  let id := moveScript linked loc log .sender 40 0 (data.take 32).length
  let sig := moveScript linked loc id .signature 96 34 ((data.drop 34).take 64).length
  moveScript linked loc sig .ephemeral 160 98 ((data.drop 98).take 33).length

def handshakeScript (log : Script) (data : List UInt8) :=
  let check := log ++ [wrapper linked loc .auth (handshakeSites data)]
  if handshakeFits data then
    let fields := fieldsScript linked loc (check ++ [wrapper linked loc .frame [sites7[3]]]) data
    let record := appendHeader loc (fields ++ [wrapper linked loc .frame recordCopySites])
      532 224 (loc.auth + 131#64) (data.drop 131).length
    record ++ [wrapper linked loc .frame acceptSites]
  else check

def tailScript (log : Script) (flag : UInt8) (data : List UInt8) :=
  if flag = 0 ∧ data.length = 32 then messageScript linked loc log data
  else if flag = 1 ∧ data.length = 24 then whoScript linked loc log data
  else if flag = 2 then handshakeScript linked loc log data
  else rejected linked loc log

def remainder (plain : List UInt8) (flag : UInt8) (log : Script) :=
  tailScript linked loc (authScript linked loc plain flag log) flag (authBytes plain)

def inspectScript (packet : ByteList) (plain : List UInt8) (log : Script) :=
  let checked := log ++ [wrapper linked loc .frame (staticSites linked plain)]
  if staticValid plain then
    let flag := (plain[8]?).getD 0
    let sized := envelopeScript linked loc packet plain flag checked
    if badSize packet.bytes.size flag (authSize plain) then sized else remainder linked loc plain flag sized
  else rejected linked loc checked

def script (packet : ByteList) (node : NodeId) : Script :=
  if size : 63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280 then
    let iv := packetIV packet.bytes (Nat.le_trans (by decide) size.1)
    let decoded := mask node iv (masked packet.bytes)
    let first := maskScript linked loc packet (ivScript linked loc packet)
    inspectScript linked loc packet decoded (cipherScript linked loc packet node first)
  else badScript linked loc packet

end
end

end Discv5.PacketDecode.RISCV64
