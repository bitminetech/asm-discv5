import ImportedProofs.Discv5PacketDecode.RISCV64.AssociatedResult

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

def authBase (initial : CPU) : Addr := clearBase initial + 23#64
def authBytes (plain : List UInt8) := (plain.drop 23).take (authSize plain)
def associatedBytes (iv : Block) (plain : List UInt8) := iv.toList ++ plain.take (23 + authSize plain)

structure AuthState (linked : LinkedImage) (initial : CPU) (packet : ByteList) (iv : Block)
    (flag : UInt8) (nonce : Vector UInt8 12) (data assoc : List UInt8) (s : CPU) : Prop where
  live : Live linked initial packet s
  src : s.reg 22 = authBase initial
  kind : s.reg 23 = flag.toBitVec.zeroExtend 64
  len : (s.reg 24).toNat = data.length
  input : Bytes s.mem (authBase initial) data
  vector : Bytes s.mem (initial.reg 12) iv.toList
  nonceBytes : Bytes s.mem (initial.reg 12 + 16#64) nonce.toList
  flagValue : s.mem.read64 (initial.reg 12 + 32#64) = flag.toBitVec.zeroExtend 64
  associated : HeaderList s.mem (initial.reg 12 + 528#64) 536 assoc
  dataBound : data.length ≤ 473
  assocBound : assoc.length ≤ 512

def RecordDescriptor (initial s : CPU) (n : Nat) : Prop :=
  Descriptor s.mem (initial.reg 12 + 200#64) 324#64 (BitVec.ofNat 64 n)

theorem AuthState.readonly (old : AuthState linked initial packet iv flag nonce data assoc s)
    (mem : t.mem = s.mem)
    (same : ∀ r ∈ ([2,18,19,20,21,22,23,24] : List Reg), t.reg r = s.reg r) :
    AuthState linked initial packet iv flag nonce data assoc t := by
  refine ⟨old.live.readonly mem (same 2 (by decide)) (same 18 (by decide)) (same 19 (by decide))
    (same 20 (by decide)) (same 21 (by decide)), (same 22 (by decide)).trans old.src,
    (same 23 (by decide)).trans old.kind, (congrArg BitVec.toNat (same 24 (by decide))).trans old.len,
    ?_, ?_, ?_, ?_, ?_, old.dataBound, old.assocBound⟩
  all_goals rw [mem]
  · exact old.input
  · exact old.vector
  · exact old.nonceBytes
  · exact old.flagValue
  · exact old.associated

theorem AuthState.written {lo hi : Nat} (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv flag nonce data assoc s)
    (writes : HeaderWrites initial s t lo hi) (low : 40 ≤ lo) (high : hi ≤ 528)
    (live : Live linked initial packet t)
    (source : t.reg 22 = s.reg 22) (kind : t.reg 23 = s.reg 23) (len : t.reg 24 = s.reg 24) :
    AuthState linked initial packet iv flag nonce data assoc t := by
  have bound : hi ≤ 1064 := by omega
  obtain ⟨vector, bytes, value⟩ := writes.header_fixed low bound state.vector state.nonceBytes state.flagValue
  have fit := state.assocBound
  refine ⟨live, source.trans state.src, kind.trans state.kind, (congrArg BitVec.toNat len).trans state.len,
    ?_, vector, bytes, value, writes.list bound 528 (by omega) (.inr high) state.associated,
    state.dataBound, state.assocBound⟩
  intro i h
  have extent := state.dataBound
  refine (writes.stack entry bound _ ?_).trans (state.input i h)
  rw [authBase, clearBase, BitVec.add_assoc, BitVec.add_assoc, show (656#64 : Addr) = BitVec.ofNat 64 656 by rfl,
    show (23#64 : Addr) = BitVec.ofNat 64 23 by rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact frame_byte_stack entry _ (by omega)

end Discv5.PacketDecode.RISCV64
