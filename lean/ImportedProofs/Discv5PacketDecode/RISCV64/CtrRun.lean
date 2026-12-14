import ImportedProofs.Discv5PacketDecode.RISCV64.CtrPrepare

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

noncomputable abbrev maskModel (linked : LinkedImage) (s : CPU) :=
  borrowedCtr linked (ctrEntered linked s)

noncomputable abbrev maskEvents (linked : LinkedImage) (s : CPU) :=
  wrapperSuccessEvents (maskModel linked s)

structure MaskCipher (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkedImage)
    (initial : CPU) (packet : ByteList) (node : NodeId) (iv : Block) (s t : CPU)
    (start m : RegisterMachine) (tick : Nat)
    (setup : List (Option (PeerWrite layout ordinary))) (peer : Option (PeerWrite layout ordinary))
    (peers : List (Option (PeerWrite layout ordinary))) (before ready final : RegisterMachine)
    (ops : List instruction) (out : CPU) : Prop where
  locals : ScheduledLocal layout ordinary linked (linkedAddress linked) m setup (ctrArgsSites linked)
    (wrapperObservations s (ctrArgsSites linked)) before
  edge : PeerLocalPath layout ordinary before [peer] [(ctrEdge linked).instr] ready
  fetch : ∀ a ∈ fetchGranules t.pc 4, ObservationGranted layout (applyPeer before peer) t 4 a
  edgeEffects : NativeEffects (applyPeer before peer) ready
  native : Discv5.SendWhoareyou.RISCV64.ObservedPath layout ordinary (maskModel linked t)
    ready peers ops final (maskEvents linked t)
  call : CtrScheduledRun (ctrAddress linked)
    (noLogicalOutsideWrite (scope linked initial packet.size).protected) tick
    (maskModel linked t) (maskEvents linked t) out
  bound : (maskEvents linked t).length ≤ 55 + expandBudget + wrapperXorBudget (maskModel linked t)
  result : WrapperSuccessResult (maskModel linked t) out (maskingKey node) (maskInputValue packet.bytes).bytes
  returned : out.pc = resumePC linked ctrSite
  data : EncodedByteList (restoreRights (ctrEntered linked t) out).mem
    (t.reg 13) (maskOutputValue packet.bytes node iv)
  kept : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = (ctrEntered linked t).reg r
  frame : ∀ p, ¬ (ctrLoan linked (ctrEntered linked t)).exclusive p → out.mem.read8 p = t.mem.read8 p
  access : ∀ group ∈ maskEvents linked t, ∀ a ∈ group,
    CallAccess (ctrLoan linked (ctrEntered linked t)) (memoryEvent a)
  view : VirtualState layout final (restoreRights (ctrEntered linked t) out)
  system : SystemRegistersAgree start final
  physical : RAMFrame ordinary start final
  rights : SamePermission initial (restoreRights (ctrEntered linked t) out)

theorem mask_cipher (entry : Entry linked initial packet node) (live : Live linked initial packet s)
    (prepared : CtrSetup linked initial packet node iv s t)
    (observed : ∀ p, layout.observed p → (scope linked initial packet.size).protected p)
    (platform : PeerPlatform layout ordinary start initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree start m)
    (metadata : RAMFrame ordinary start m) (tick : Nat)
    (setup : List (Option (PeerWrite layout ordinary))) (count : setup.length = (ctrArgsSites linked).length)
    (peer : Option (PeerWrite layout ordinary)) (peers : List (Option (PeerWrite layout ordinary)))
    (length : peers.length = (maskEvents linked t).length) :
    ∃ before ready final ops out, MaskCipher layout ordinary linked initial packet node iv s t
      start m tick setup peer peers before ready final ops out := by
  obtain ⟨before, locals, projected, sys, ram⟩ :=
    prepared.path.scheduled platform view system live.rights metadata setup count
  have after := prepared.live
  obtain ⟨ready, edge, arrived, fixed, outside, effects, fetch⟩ := mask_ctr_enter platform prepared.call
    (after.loaded entry) ((sameExec after.rights _ _).trans entry.wrapperExec) projected (system.trans sys)
    after.rights (metadata.trans ram) peer
  have kept := (system.trans sys).trans fixed
  have physical := (metadata.trans ram).trans outside
  obtain ⟨image, literals, exec⟩ := after.ctr entry
  obtain ⟨out, call, bound, result, back, _, data, gp, frame, access, native⟩ :=
    mask_ctr_invoke (iv := iv) entry prepared.registers after.reads prepared.input prepared.output
      prepared.ivBytes prepared.key image literals exec observed platform arrived kept after.rights physical tick
  obtain ⟨final, ops, run, agreement, unchanged, memory, rights⟩ := native peers length
  exact ⟨before, ready, final, ops, out, locals, edge, fetch, effects, run, call, bound, result, back,
    data, gp, frame, access, agreement, kept.trans unchanged, physical.trans memory, rights⟩

end Discv5.PacketDecode.RISCV64
