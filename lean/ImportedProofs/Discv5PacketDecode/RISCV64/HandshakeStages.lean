import ImportedProofs.Discv5PacketDecode.RISCV64.HandshakeChecks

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
theorem handshake_guards (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv 2 nonce data assoc s)
    (pc : s.pc = linkedAddress linked + 426#64) :
    ∃ block out, LogicalLocalPath linked (linkedAddress linked) s block out ∧
      AuthState linked initial packet iv 2 nonce data assoc out ∧ out.mem = s.mem ∧
      ((handshakeFits data ∧ out.pc = linkedAddress linked + 470#64 ∧
        out.reg 5 = BitVec.ofNat 64 (data.length - 131)) ∨
       (¬ handshakeFits data ∧ out.pc = linkedAddress linked + 540#64)) := by
  obtain ⟨first, firstState, firstMem, a⟩ := handshake_min entry state pc
  generalize minimumHandshake s = q at first firstState firstMem a
  split at a
  next small => exact ⟨_, q, first, firstState, firstMem, .inr ⟨fun h => Nat.not_lt.mpr h.1 small, a⟩⟩
  next enough =>
    obtain ⟨sig, sigState, sigMem, b⟩ :=
      handshake_field .signature entry firstState a 32 rfl (by omega) 64 rfl
    generalize checkHandshakeSize .signature q = r at sig sigState sigMem b
    have second := first.append sig
    have m2 := sigMem.trans firstMem
    split at b
    next correct =>
      obtain ⟨key, keyState, keyMem, c⟩ :=
        handshake_field .ephemeral entry sigState b 33 rfl (by omega) 33 rfl
      generalize checkHandshakeSize .ephemeral r = u at key keyState keyMem c
      have third := second.append key
      have m3 := keyMem.trans m2
      split at c
      next keyOk =>
        obtain ⟨limit, limitState, limitMem, count, d⟩ :=
          handshake_limit entry keyState c (by omega)
        refine ⟨_, _, third.append limit, limitState, limitMem.trans m3, ?_⟩
        split at d
        next ok => exact .inl ⟨⟨by omega, correct, keyOk, ok⟩, d, count⟩
        next big => exact .inr ⟨fun h => big h.2.2.2, d⟩
      next bad => exact ⟨_, u, third, keyState, m3, .inr ⟨fun h => bad h.2.2.1, c⟩⟩
    next bad => exact ⟨_, r, second, sigState, m2, .inr ⟨fun h => bad h.2.1, b⟩⟩

theorem handshake_stage (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv 2 nonce data assoc s)
    (pc : s.pc = linkedAddress linked + 426#64) :
    ∃ block out, LogicalLocalPath linked (linkedAddress linked) s block out ∧
      ((handshakeFits data ∧ AuthState linked initial packet iv 2 nonce data assoc out ∧ out.mem = s.mem ∧
        out.pc = linkedAddress linked + 470#64 ∧ out.reg 5 = BitVec.ofNat 64 (data.length - 131)) ∨
       (Returned initial s out 6#64 ∧ authReference iv 2 nonce data assoc = none)) := by
  obtain ⟨b, q, path, next, mem, good | bad⟩ := handshake_guards entry state pc
  · exact ⟨b, q, path, .inl ⟨good.1, next, mem, good.2⟩⟩
  · obtain ⟨out, finish, ret⟩ := reject_return entry next.live bad.2
    refine ⟨_, out, path.append finish, .inr ⟨⟨ret.pc, ret.stack, ret.result, ret.saved, ret.memory.trans mem⟩, ?_⟩⟩
    rw [authReference, v4_handshake_fields, if_neg bad.1]; rfl

end Discv5.PacketDecode.RISCV64
