import ImportedProofs.Discv5PacketDecode.RISCV64.AuthMove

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

open EthLibPacket.Networking.Discv5 (Authdata PROTOCOL_ID mask)
variable {iv' : Block} {flag : UInt8} {nonce : Vector UInt8 12} {data assoc : List UInt8}
  {count : Nat}

theorem RecordDescriptor.empty (desc : RecordDescriptor initial s 0) :
    EncodedByteList s.mem (initial.reg 12 + 200#64) ⟨324, 24, ByteArray.empty⟩ := by
  refine ⟨desc.size, desc.offset, desc.countValue, ?_⟩
  intro i
  exact Fin.elim0 i

theorem AuthState.output (state : AuthState linked initial packet iv flag nonce data assoc s)
    {auth : Authdata} (kind : flag = auth.flag)
    (body : authEncoding s.mem (initial.reg 12) auth)
    (record : recordCountZero s.mem (initial.reg 12) auth) :
    HeaderEncoding s.mem (initial.reg 12) ⟨iv, nonce, auth, assoc⟩ :=
  ⟨state.vector, state.nonceBytes, by change _ = auth.flag.toBitVec.zeroExtend 64; rw [← kind]; exact state.flagValue,
    body, record, state.associated.encoded⟩

def acceptSites := [successSite, successJumpSite] ++ restoreSites ++ [returnSite]
def finishSites (stage : AuthCompletion) := [stage.site] ++ acceptSites

theorem auth_finish (stage : AuthCompletion) (entry : Entry linked initial packet node)
    (live : Live linked initial packet s)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 stage.offset) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s (finishSites stage) out ∧ Returned initial s out 0#64 := by
  obtain ⟨jump, atReturn, mem, _⟩ := auth_completion_executed stage pc (live.loaded entry)
    ((sameExec live.rights _ _).trans entry.wrapperExec)
  have next : Live linked initial packet (stage.step s) := live.readonly mem rfl rfl rfl rfl rfl
  obtain ⟨out, path, ret⟩ := accept_return entry next atReturn
  exact ⟨out, jump.append path, ret.pc, ret.stack, ret.result, ret.saved, ret.memory.trans mem⟩

def authReference (iv : Block) (flag : UInt8) (nonce : Vector UInt8 12) (data assoc : List UInt8) :=
  (v4Auth flag data).map fun auth => (⟨iv, nonce, auth, assoc⟩ : Header)

theorem Fields.auth {plain : List UInt8} (fields : Fields packet node iv plain flag nonce)
    (ok : ¬ badSize packet.bytes.size flag (authSize plain)) :
    reference node packet.bytes = authReference iv flag nonce (authBytes plain) (associatedBytes iv plain) := by
  rw [fields.decode, if_neg ok]
  rfl

def Success (initial before out : CPU) (spec : Option Header) : Prop :=
  Returned initial before out 0#64 ∧
    ∃ value, spec = some value ∧ HeaderEncoding out.mem (initial.reg 12) value

theorem accepted_header {spec : Option Header} {value : Header}
    (ret : Returned initial s t 0#64) (result : spec = some value)
    (header : HeaderEncoding s.mem (initial.reg 12) value) :
    Success initial s t spec :=
  ⟨ret, value, result, by rw [ret.memory]; exact header⟩

end Discv5.PacketDecode.RISCV64
