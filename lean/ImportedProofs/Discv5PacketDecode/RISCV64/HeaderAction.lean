import ImportedProofs.Discv5PacketDecode.RISCV64.HeaderCopy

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

variable {offset lo : Nat} {src : Addr} {data : List UInt8}
  {site : Site} {ready final : RegisterMachine}
  {peer : Option (PeerWrite layout ordinary)} {peers : List (Option (PeerWrite layout ordinary))}

structure HeaderAction (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage)
    (initial : CPU) (packet : ByteList) (offset lo : Nat) (src : Addr) (data : List UInt8)
    (s t : CPU) (m ready final : RegisterMachine) (site : Site)
    (peer : Option (PeerWrite layout ordinary)) (peers : List (Option (PeerWrite layout ordinary))) : Prop where
  siteOf : siteAt linked offset = some site
  enter : PeerLocalPath layout ordinary m [peer] [site.instr] ready
  grants : ∀ a ∈ fetchGranules s.pc 4, ObservationGranted layout (applyPeer m peer) s 4 a
  effects : NativeEffects (applyPeer m peer) ready
  body : ScheduledCopyPath layout ordinary (copyAddress linked) ready peers
    (publicTrace (copyAddress linked) data.length (initial.reg 12 + BitVec.ofNat 64 lo) src) final
  result : CopyResult (copyProfile linked) layout ordinary (enteredState linked offset s) t ready final
  frame : HeaderCopied linked initial packet s t offset lo data
  system : SystemRegistersAgree m final
  physical : RAMFrame ordinary m final
  audit : CopyAudit layout ordinary linked (enteredState linked offset s) ready final peers
  advanced : t.reg 10 = initial.reg 12 + BitVec.ofNat 64 (lo + data.length)

theorem HeaderArgs.execute (entry : Entry linked initial packet node)
    (live : Live linked initial packet s)
    (args : HeaderArgs linked initial s offset lo src data)
    (atCopy : offset ∈ copySites)
    (platform : PeerPlatform layout ordinary start initial) (view : VirtualState layout m s)
    (system : SystemRegistersAgree start m) (frame : RAMFrame ordinary start m)
    (physical : ∀ a, ordinary a → placement.ordinary a)
    (childGrant : ∀ ready, VirtualState layout ready (enteredState linked offset s) →
      SystemRegistersAgree start ready → RAMFrame ordinary start ready →
      CopyRegionGrant layout placement (copyProfile linked) (enteredState linked offset s) ready)
    (edge : Option (PeerWrite layout ordinary)) (tail : List (Option (PeerWrite layout ordinary)))
    (ticks : tail.length = 7 * data.length + 2) :
    ∃ out site ready final, HeaderAction layout ordinary linked initial packet offset lo src data
      s out m ready final site edge tail := by
  obtain ⟨site, ready, out, final, pos, call, grant, fx, path, result, raw, pc, sys, ram, progress, audit⟩ :=
    copy_at platform atCopy args.pc (live.loaded entry) ((sameExec live.rights _ _).trans entry.wrapperExec)
      view system live.rights frame physical childGrant edge tail (by rw [args.count]; exact ticks)
  rw [args.dst, args.source, args.count] at path
  refine ⟨out, site, ready, final, pos, call, grant, fx, path, result,
    args.copied entry live result raw pc, sys, ram, audit, ?_⟩
  rw [progress, args.dst, BitVec.ofNat_add, ← args.count, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.add_assoc]

end Discv5.PacketDecode.RISCV64
