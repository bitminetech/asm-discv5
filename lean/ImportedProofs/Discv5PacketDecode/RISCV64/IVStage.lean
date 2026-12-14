import ImportedProofs.Discv5PacketDecode.RISCV64.LengthStage
import ImportedProofs.Discv5PacketDecode.RISCV64.PacketSlices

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
set_option maxHeartbeats 5500000

def initialIVSites (linked : LinkedImage) (count : Nat) : List Site :=
  lengthSites linked count ++ ivSites

def initialIVState (linked : LinkedImage) (s : CPU) (count : Nat) : CPU :=
  ivArgs (afterLength linked s count)

theorem initial_iv {linked : LinkedImage} {s : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked s packet node) (size : 63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280) :
    let count := packet.bytes.size
    let before := afterLength linked s count
    let args := initialIVState linked s count
    LogicalLocalPath linked (linkedAddress linked) s (initialIVSites linked count) args ∧
    args.pc = callPC linked 68 ∧ args.mem = saveMemory s ∧
    args.reg 10 = s.reg 12 ∧ args.reg 11 = s.reg 10 + BitVec.ofNat 64 packet.offset ∧
    args.reg 12 = 16#64 ∧ args.reg 20 = s.reg 10 + BitVec.ofNat 64 packet.offset ∧
    args.reg 2 = frameBase s ∧ (args.reg 21).toNat = count ∧
    EncodedByteList before.mem (before.reg 9) packet := by
  let before := afterLength linked s packet.bytes.size
  obtain ⟨path, pc, mem, sp, input, _, dst, count⟩ := length_stage entry
  have init : EncodedByteList before.mem (before.reg 9) packet := by
    rw [show before.mem = saveMemory s from mem, show before.reg 9 = s.reg 10 from input]
    exact saved_input entry
  have loaded : WrapperLoaded linked (linkedAddress linked) before.mem := by
    rw [show before.mem = saveMemory s from mem, ← (setup_shape linked s).2.2.2.2.2.2.2]
    exact setup_loaded entry
  have address : (s.reg 10 + 8#64).toNat % 8 = 0 := by
    have aligned := entry.argumentsAligned 10 (by decide)
    rw [BitVec.toNat_add]
    change ((s.reg 10).toNat + 8) % 2 ^ 64 % 8 = 0
    omega
  have full : 8 + 8 ≤ (inputBuffer s packet.size).bytes := by
    change 16 ≤ packet.size
    obtain ⟨head, _, _, _⟩ := entry.packetLayout
    omega
  have region := caller_region_read s.mem (inputBuffer s packet.size) entry.packetAccess.valid
    entry.packetAccess.bytes 8 8 full
  have permit : (Access.read (before.reg 9 + 8#64) .double).permitted before.mem = true := by
    simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq, show before.reg 9 = s.reg 10 from input]
    exact ⟨address, path.read_carry _ _ region⟩
  obtain ⟨iv, reached⟩ := iv_executed (pc.trans (if_pos size)) loaded
    ((sameExec path.permissions _ _).trans entry.wrapperExec) permit
  obtain ⟨header, _, ivLength, _, ivCount, ivStack, sameMemory⟩ := iv_shape before
  obtain ⟨source, packetPayload⟩ := iv_args_source init
  exact ⟨path.append iv, reached, sameMemory.trans mem, header.trans dst,
    source.trans (congrArg (· + BitVec.ofNat 64 packet.offset) input), ivLength,
    packetPayload.trans (congrArg (· + BitVec.ofNat 64 packet.offset) input),
    ivStack.trans sp, (congrArg BitVec.toNat ivCount).trans count, init⟩

theorem initial_iv_copied {linked : LinkedImage} {s : CPU} {packet : ByteList} {node : NodeId}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine} {placement : Placement}
    (entry : Entry linked s packet node)
    (size : 63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280)
    (platform : PeerPlatform layout ordinary m s) (view : VirtualState layout m s)
    (physical : ∀ a, ordinary a → placement.ordinary a)
    (childGrant : ∀ ready, VirtualState layout ready
        (enteredState linked 68 (initialIVState linked s packet.bytes.size)) →
      SystemRegistersAgree m ready → RAMFrame ordinary m ready →
      CopyRegionGrant layout placement (copyProfile linked)
        (enteredState linked 68 (initialIVState linked s packet.bytes.size)) ready)
    (localPeers : List (Option (PeerWrite layout ordinary)))
    (localTicks : localPeers.length = (initialIVSites linked packet.bytes.size).length)
    (edgePeer : Option (PeerWrite layout ordinary))
    (copyPeers : List (Option (PeerWrite layout ordinary))) (copyTicks : copyPeers.length = 114) :
    let code := initialIVSites linked packet.bytes.size
    let args := initialIVState linked s packet.bytes.size
    ∃ before ready final out site,
      ScheduledLocal layout ordinary linked (linkedAddress linked) m localPeers code
        (wrapperObservations s code) before ∧
      siteAt linked 68 = some site ∧ PeerLocalPath layout ordinary before [edgePeer] [site.instr] ready ∧
      (∀ a ∈ fetchGranules args.pc 4, ObservationGranted layout (applyPeer before edgePeer) args 4 a) ∧
      NativeEffects (applyPeer before edgePeer) ready ∧ ScheduledCopyPath layout ordinary
        (copyAddress linked) ready copyPeers
        (publicTrace (copyAddress linked) 16 (s.reg 12) (s.reg 10 + BitVec.ofNat 64 packet.offset)) final ∧
      CopyResult (copyProfile linked) layout ordinary (enteredState linked 68 args) out ready final ∧
      Bytes out.mem (s.reg 12) (packetIV packet.bytes (by obtain ⟨small, _⟩ := size; omega)).toList ∧
      (∀ a, out.mem.rawPerm a = args.mem.rawPerm a) ∧ out.pc = resumePC linked 68 ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      CopyAudit layout ordinary linked (enteredState linked 68 args) ready final copyPeers := by
  let pre := afterLength linked s packet.bytes.size
  let args := initialIVState linked s packet.bytes.size
  obtain ⟨run, pc, mem, dst, src, length, _, _, _, encoded⟩ := initial_iv entry size
  have loaded : WrapperLoaded linked (linkedAddress linked) args.mem := by
    rw [show args.mem = saveMemory s from mem, ← (setup_shape linked s).2.2.2.2.2.2.2]
    exact setup_loaded entry
  obtain ⟨before, localRun, projected, sys, frame⟩ := run.scheduled platform view
    (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) localPeers localTicks
  have count : copyPeers.length = 7 * (args.reg 12).toNat + 2 := by
    rw [show args.reg 12 = 16#64 from length]
    exact copyTicks
  obtain ⟨site, ready, out, final, edge, entered, grants, effects, copied, result, raw,
    returned, fixed, outside, _, audit⟩ := copy_at platform (offset := 68) (by decide) pc loaded
      ((sameExec run.permissions _ _).trans entry.wrapperExec) projected sys run.permissions frame
      physical childGrant edgePeer copyPeers count
  have header : pre.reg 19 = s.reg 12 := (iv_shape pre).1.symm.trans dst
  have iv := iv_copy_result (linked := linked) (by obtain ⟨small, _⟩ := size; omega) encoded result
  rw [header] at iv
  rw [dst, src, length] at copied
  exact ⟨before, ready, final, out, site, localRun, edge, entered, grants, effects, copied, result, iv, raw,
    returned, sys.trans fixed, frame.trans outside, audit⟩

end Discv5.PacketDecode.RISCV64
