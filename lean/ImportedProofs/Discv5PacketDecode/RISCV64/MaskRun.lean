import ImportedProofs.Discv5PacketDecode.RISCV64.MaskDescriptorResult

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
set_option maxHeartbeats 600000

open Discv5.Reseed.RISCV64 (SamePermission)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
  {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
  {placement : Placement}

set_option autoImplicit false

theorem mask_run (entry : Entry linked initial packet node)
    (large : 16 ≤ packet.bytes.size) (pc : s.pc = resumePC linked 68)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (permissions : SamePermission initial s)
    (size : (s.reg 21).toNat = packet.bytes.size) (stack : s.reg 2 = frameBase initial)
    (payload : s.reg 20 = initial.reg 10 + BitVec.ofNat 64 packet.offset)
    (encoded : EncodedByteList s.mem (initial.reg 10) packet)
    (platform : PeerPlatform layout ordinary start initial) (view : VirtualState layout m s)
    (system : SystemRegistersAgree start m) (frame : RAMFrame ordinary start m)
    (physical : ∀ a, ordinary a → placement.ordinary a)
    (childGrant : ∀ ready, VirtualState layout ready (maskChild linked s packet.bytes.size) →
      SystemRegistersAgree start ready → RAMFrame ordinary start ready →
      CopyRegionGrant layout placement (copyProfile linked) (maskChild linked s packet.bytes.size) ready)
    (localPeers : List (Option (PeerWrite layout ordinary)))
    (localTicks : localPeers.length = (maskPreCopySites linked packet.bytes.size).length)
    (edgePeer : Option (PeerWrite layout ordinary))
    (copyPeers : List (Option (PeerWrite layout ordinary)))
    (copyTicks : copyPeers.length = 7 * (maskInputValue packet.bytes).bytes.size + 2) :
    let code := maskPreCopySites linked packet.bytes.size
    let args := maskPreCopy s packet.bytes.size
    ∃ before ready final out site,
      ScheduledLocal layout ordinary linked (linkedAddress linked) m localPeers code
        (wrapperObservations s code) before ∧
      siteAt linked 138 = some site ∧ PeerLocalPath layout ordinary before [edgePeer] [site.instr] ready ∧
      (∀ a ∈ fetchGranules args.pc 4, ObservationGranted layout (applyPeer before edgePeer) args 4 a) ∧
      NativeEffects (applyPeer before edgePeer) ready ∧
      ScheduledCopyPath layout ordinary (copyAddress linked) ready copyPeers
        (publicTrace (copyAddress linked) (maskInputValue packet.bytes).bytes.size
          (frameBase initial + 136#64) (initial.reg 10 + BitVec.ofNat 64 (packet.offset + 16))) final ∧
      CopyResult (copyProfile linked) layout ordinary (maskChild linked s packet.bytes.size) out ready final ∧
      EncodedByteList out.mem (frameBase initial + 112#64) (maskInputValue packet.bytes) ∧
      out.mem.read64 (frameBase initial + 632#64) = 520#64 ∧
      (∀ a, out.mem.rawPerm a = args.mem.rawPerm a) ∧ out.pc = resumePC linked 138 ∧
      SamePermission initial out ∧ SystemRegistersAgree start final ∧ RAMFrame ordinary start final ∧
      CopyAudit layout ordinary linked (enteredState linked 138 args) ready final copyPeers := by
  dsimp only [maskChild] at childGrant ⊢
  obtain ⟨path, called, dst, src, n, count, bytes, _, frozen⟩ :=
    mask_pre_copy entry large pc loaded permissions size stack payload encoded
  have decode : ∀ {ready final : RegisterMachine} {out : CPU},
      CopyResult (copyProfile linked) layout ordinary (maskChild linked s packet.bytes.size) out ready final →
      EncodedByteList out.mem (frameBase initial + 112#64) (maskInputValue packet.bytes) ∧
      out.mem.read64 (frameBase initial + 632#64) = 520#64 :=
    fun result => mask_descriptor_result (s := s) (packet := packet) (linked := linked) stack count bytes n result
  dsimp only [maskChild] at decode
  generalize maskPreCopy s packet.bytes.size = args at path called dst src n bytes frozen childGrant decode ⊢
  have image := wrapper_outside_stack (out := args) entry loaded frozen
  have rights : SamePermission initial args := fun a => (permissions a).trans (path.permissions a)
  obtain ⟨before, run, projected, sys, ram⟩ :=
    path.scheduled platform view system permissions frame localPeers localTicks
  have ticks : copyPeers.length = 7 * (args.reg 12).toNat + 2 := by
    rw [show (args.reg 12).toNat = _ from n]
    exact copyTicks
  obtain ⟨site, ready, out, final, edge, entered, grants, effects, copied, result, raw,
      returned, stable, outside, _, audit⟩ :=
    copy_at (s := args) (linked := linked) platform (offset := 138) (by decide) called image
      ((sameExec rights _ _).trans entry.wrapperExec) projected (system.trans sys) rights
      (frame.trans ram) physical childGrant edgePeer copyPeers ticks
  obtain ⟨input, capacity⟩ := decode result
  rw [n, dst, src] at copied
  exact ⟨_, _, _, _, _, run, edge, entered, grants, effects, copied, result, input, capacity, raw,
    returned, fun a => (rights a).trans (result.permission a), (system.trans sys).trans stable,
    (frame.trans ram).trans outside, audit⟩

end Discv5.PacketDecode.RISCV64
