import ImportedProofs.Discv5PacketDecode.RISCV64.Run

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

theorem edge_system {k : Nat} (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start) (before : Cursor layout ordinary start m s)
    (same : SamePermission initial s) (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (member : k ∈ externalCallSites) (run : Edge layout ordinary linked k s m last peer) :
    SystemRegistersAgree start last := by
  obtain ⟨site, edge, pc, actual, _, _⟩ := run
  have pos : s.pc = linkedAddress linked + BitVec.ofNat 64 site.offset := by rw [siteAt_offset edge]; exact pc
  obtain ⟨even, fetch⟩ := localFetchPermissions (siteAt_member edge) pos
    (image_fits linked) (image_aligned linked) loaded ((sameExec same _ _).trans entry.wrapperExec)
  obtain ⟨ready, path, _, sys, _, _, _⟩ := enter_scheduled_child env.platform edge member pc loaded before.view
    before.system same before.physical fetch even peer
  cases path with
  | cons ran _ tail =>
    cases tail
    cases actual with
    | cons step _ rest =>
      cases rest
      rw [ran] at step
      cases step
      exact before.system.trans sys

theorem Run.copy (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (space : CopySpace linked initial packet src dst n)
    (here : offset ∈ copySites)
    (shared : ∀ a, (scope linked initial packet.size).shared a → s.mem.read8 a = initial.mem.read8 a)
    (stack : s.reg 2 = frameBase initial)
    (source : s.reg 11 = src) (target : s.reg 10 = dst) (length : (s.reg 12).toNat = n)
    (before : Cursor layout ordinary start m s) (same : SamePermission initial s)
    (pc : s.pc = callPC linked offset) (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (plan : Timeline layout ordinary) (tick : Nat) :
    ∃ ready final out, Run plan linked initial packet tick m s [.copy offset src dst n]
      (tick + (1 + (7*n+2))) final out ∧ Cursor layout ordinary start final out ∧
      CopyResult (copyProfile linked) layout ordinary (enteredState linked offset s) out ready final ∧
      (∀ a, out.mem.rawPerm a = s.mem.rawPerm a) ∧ out.pc = resumePC linked offset ∧
      out.reg 10 = s.reg 10 + s.reg 12 := by
  have grant := fun ready => copy_grant (m := ready) entry env space here shared stack source target length
  obtain ⟨site, ready, out, final, pos, call, grants, effects, body, result, raw, back, sys, ram, advanced, audit⟩ :=
    copy_at env.platform here pc loaded ((sameExec same _ _).trans entry.wrapperExec) before.view before.system
      same before.physical env.ordinaryRAM grant (plan tick) (ticks plan (tick+1) (7*n+2))
      (by rw [ticks_length, length])
  have edge : Edge layout ordinary linked offset s m ready (plan tick) :=
    ⟨site, pos, pc, call, grants, effects⟩
  obtain ⟨op, branch⟩ := edge.segment entry before.view
  obtain ⟨_, _, member, _, _⟩ := copy_sites linked here
  have stable := edge_system entry env before same loaded member edge
  obtain ⟨ops, segment, cost⟩ := Segment.copy entry.back env.platform stable body audit
  rw [source, target, length] at body
  refine ⟨ready, final, out, .single ⟨before.view, result.cpu, copy_fixed result,
    .copy here space ⟨source, target, length⟩ edge body audit result,
    _, branch.append segment, ?_⟩, ⟨result.cpu, before.system.trans sys, before.physical.trans ram⟩,
    result, raw, back, advanced⟩
  rw [List.length_append, cost]
  rfl

end Discv5.PacketDecode.RISCV64
