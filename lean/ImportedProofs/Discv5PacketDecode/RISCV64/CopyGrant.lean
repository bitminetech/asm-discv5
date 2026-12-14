import ImportedProofs.Discv5PacketDecode.RISCV64.CopyEntry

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

open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (codeRegion output pointer sourcePointer)
open Discv5.LoadBE.RISCV64 (textRegion byteLoan)
variable {offset n : Nat} {src dst : Addr}

theorem copy_grant (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (space : CopySpace linked initial packet src dst n)
    (here : offset ∈ copySites)
    (shared : ∀ a, (scope linked initial packet.size).shared a → s.mem.read8 a = initial.mem.read8 a)
    (stack : s.reg 2 = frameBase initial)
    (source : s.reg 11 = src) (target : s.reg 10 = dst) (length : (s.reg 12).toNat = n)
    (view : VirtualState layout m (enteredState linked offset s))
    (system : SystemRegistersAgree start m) (frame : RAMFrame ordinary start m) :
    CopyRegionGrant layout placement (copyProfile linked) (enteredState linked offset s) m := by
  have sp := (entered_reg linked offset s 2 (by decide)).trans stack
  have input := (entered_reg linked offset s 11 (by decide)).trans source
  have dest := (entered_reg linked offset s 10 (by decide)).trans target
  have len := (congrArg BitVec.toNat (entered_reg linked offset s 12 (by decide))).trans length
  have link : (enteredState linked offset s).reg 1 = resumePC linked offset := by
    change (s.put 1 (resumePC linked offset)).reg 1 = _
    simp (config := {decide := true}) [reg_put]
  have callee := copy_entry (s := enteredState linked offset s) entry env space here shared sp input dest len
    (copy_continuation here linked).2.2 link view system frame
  have spans := copy_spans view input dest len
  have write (i : Nat) (h : i < (output m).size) :
      (scope linked initial packet.size).exclusive (pointer m + BitVec.ofNat 64 i) := by
    have hit := span_offset callee.outputFit h
    apply space.target
    rw [← spans.2]; exact hit
  refine ⟨?_, env.mapping, ?_, ?_, ?_, ?_, ?_⟩
  · rw [copy_profile]; exact callee
  · rw [copy_profile]
    intro a hit
    exact (env.observed a).mpr (.inl (.inr (.inr (.inr (.inr (.inr (.inl hit)))))))
  · intro i h
    apply (env.observed _).mpr
    apply space.source
    rw [← spans.1]
    exact span_offset callee.inputFit (i := i) h
  · intro i h
    exact (env.observed _).mpr (.inr (write i h))
  · intro i h
    exact env.owned _ (write i h)
  · intro i h
    exact env.unique _ (write i h)

end Discv5.PacketDecode.RISCV64
