import ImportedProofs.Discv5PacketDecode.RISCV64.CopyRun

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

open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (codeRegion output pointer sourcePointer)
open Discv5.LoadBE.RISCV64 (textRegion byteLoan)
variable {offset n : Nat} {src dst : Addr}

structure Reached (plan : Timeline layout ordinary) (linked : LinkedImage) (initial : CPU)
    (packet : ByteList) (start : RegisterMachine) (s : CPU) : Prop where
  execution : ∃ trace finish final, Run plan linked initial packet 0 start initial trace finish final s ∧
    Cursor layout ordinary start final s

theorem Reached.block (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start) (before : Reached plan linked initial packet start s)
    (same : SamePermission initial s)
    (path : LogicalLocalPath linked (linkedAddress linked) s sites' t) :
    Reached plan linked initial packet start t := by
  obtain ⟨_, tick, m, previous, cursor⟩ := before.execution
  obtain ⟨_, stage, next⟩ := Run.wrapper entry env cursor same path plan tick
  exact ⟨_, _, _, previous.join stage, next⟩

theorem Reached.copy (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (space : CopySpace linked initial packet src dst n)
    (here : offset ∈ copySites)
    (shared : ∀ a, (scope linked initial packet.size).shared a → s.mem.read8 a = initial.mem.read8 a)
    (stack : s.reg 2 = frameBase initial)
    (source : s.reg 11 = src) (target : s.reg 10 = dst) (length : (s.reg 12).toNat = n)
    (before : Reached plan linked initial packet start s)
    (same : SamePermission initial s) (pc : s.pc = callPC linked offset)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem) :
    ∃ ready final out, Reached plan linked initial packet start out ∧
      CopyResult (copyProfile linked) layout ordinary (enteredState linked offset s) out ready final ∧
      (∀ a, out.mem.rawPerm a = s.mem.rawPerm a) ∧ out.pc = resumePC linked offset ∧
      out.reg 10 = s.reg 10 + s.reg 12 := by
  obtain ⟨_, tick, m, previous, cursor⟩ := before.execution
  obtain ⟨_, _, out, stage, next, result, raw, back, addr⟩ :=
    Run.copy entry env space here shared stack source target length cursor same pc loaded plan tick
  exact ⟨_, _, out, ⟨_, _, _, previous.join stage, next⟩, result, raw, back, addr⟩

theorem Reached.header {data : List UInt8} {lo : Nat} (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start) (before : Reached plan linked initial packet start s)
    (live : Live linked initial packet s)
    (args : HeaderArgs linked initial s offset lo src data)
    (space : CopySpace linked initial packet src (initial.reg 12 + BitVec.ofNat 64 lo) data.length)
    (here : offset ∈ copySites) :
    ∃ out, Reached plan linked initial packet start out ∧
      HeaderCopied linked initial packet s out offset lo data ∧
      out.reg 10 = initial.reg 12 + BitVec.ofNat 64 (lo + data.length) := by
  obtain ⟨_, _, out, path, copy, raw, pc, advance⟩ := before.copy entry env space here
    live.shared live.stack args.source args.dst args.count live.rights args.pc (live.loaded entry)
  refine ⟨out, path, args.copied entry live copy raw pc, ?_⟩
  rw [advance, args.dst, BitVec.ofNat_add, ← args.count, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.add_assoc]

end Discv5.PacketDecode.RISCV64
