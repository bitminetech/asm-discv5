import ImportedProofs.Discv5PacketDecode.RISCV64.MaskCopyResult
import ImportedProofs.Discv5PacketDecode.RISCV64.ReadCarry

namespace Discv5.PacketDecode.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (CallAccess)
open Crypto.Reference (ByteList)
open Crypto.AES128CTR.RISCV64 hiding constantRegion
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform VirtualState PeerWrite PeerLocalPath
  SamePermission applyPeer NativeEffects ObservationGranted fetchGranules)
open Discv5.MessageDecrypt.RISCV64 (restoreRights noLogicalOutsideWrite)
open EthLibPacket.Networking.Discv5 (NodeId maskingKey)
open EthLibPacket.Cryptography.Aes (Block)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

def ctrEntered (linked : LinkedImage) (s : CPU) : CPU := enteredState linked ctrSite s

theorem ctr_edge (linked : LinkedImage) : siteAt linked ctrSite = some (ctrEdge linked) := by
  cases linked <;> rfl

theorem ctr_entered_regs {linked : LinkedImage} {initial s : CPU}
    (args : CtrRegisters initial s) : CtrRegisters initial (ctrEntered linked s) :=
  ⟨(entered_reg _ _ _ 2 (by decide)).trans args.stack, (entered_reg _ _ _ 10 (by decide)).trans args.key,
    (entered_reg _ _ _ 11 (by decide)).trans args.counter, (entered_reg _ _ _ 12 (by decide)).trans args.input,
    (entered_reg _ _ _ 13 (by decide)).trans args.output⟩

theorem ctr_args_registers {initial s : CPU} (stack : s.reg 2 = frameBase initial)
    (key : s.reg 18 = initial.reg 11) (iv : s.reg 19 = initial.reg 12) :
    CtrRegisters initial (ctrArgs s) := by
  have shape := ctr_args_shape s
  exact ⟨shape.2.2.2.2.1.trans stack, shape.1.trans key, shape.2.1.trans iv,
    shape.2.2.1.trans (congrArg (· + 112#64) stack),
    shape.2.2.2.1.trans (congrArg (· + 632#64) stack)⟩

theorem mask_ctr_enter {linked : LinkedImage} {initial s : CPU}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
    (platform : PeerPlatform layout ordinary start initial)
    (pc : s.pc = callPC linked ctrSite)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (executable : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (view : VirtualState layout m s) (system : SystemRegistersAgree start m)
    (permissions : SamePermission initial s) (metadata : RAMFrame ordinary start m)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ ready, PeerLocalPath layout ordinary m [peer] [(ctrEdge linked).instr] ready ∧
      VirtualState layout ready (ctrEntered linked s) ∧ SystemRegistersAgree m ready ∧
      RAMFrame ordinary m ready ∧ NativeEffects (applyPeer m peer) ready ∧
      (∀ a ∈ fetchGranules s.pc 4, ObservationGranted layout (applyPeer m peer) s 4 a) := by
  have edge := ctr_edge linked
  have atSite := pc
  change s.pc = linkedAddress linked + BitVec.ofNat 64 ctrSite at atSite
  rw [← siteAt_offset edge] at atSite
  obtain ⟨even, grants⟩ := localFetchPermissions (siteAt_member edge) atSite
    (image_fits linked) (image_aligned linked) loaded executable
  exact enter_scheduled_child platform edge (by decide +kernel) pc loaded view system permissions
    metadata grants even peer

theorem ctr_entered_pc (linked : LinkedImage) (s : CPU) : (ctrEntered linked s).pc = ctrAddress linked := by
  cases linked <;> rfl

theorem ctr_entered_link (linked : LinkedImage) (s : CPU) :
    (ctrEntered linked s).reg 1#5 = resumePC linked ctrSite ∧
    ((ctrEntered linked s).reg 1#5).toNat % 2 = 0 := by
  have link : (ctrEntered linked s).reg 1#5 = resumePC linked ctrSite := by
    change (s.put 1 (resumePC linked ctrSite)).reg 1 = _
    simp (config := {decide := true}) [reg_put]
  refine ⟨link, ?_⟩
  rw [link]
  cases linked <;> decide +kernel

theorem mask_ctr_invoke {linked : LinkedImage} {initial s : CPU} {packet : ByteList}
    {node : NodeId} {iv : Block} {layout : TranslatedMemory} {ordinary : Addr → Prop} {start ready : RegisterMachine}
    (entry : Entry linked initial packet node)
    (regs : CtrRegisters initial s)
    (reads : ReadCarry initial.mem s.mem)
    (encoded : EncodedByteList s.mem (s.reg 12) (maskInputValue packet.bytes))
    (capacity : wrapperOutputCapacity s = 520#64)
    (counter : ∀ j : Fin 16, s.mem.read8 (atByte (s.reg 11#5) j.val) = iv[j].toBitVec)
    (key : ∀ j : Fin 16, s.mem.read8 (atByte (s.reg 10#5) j.val) = (maskingKey node)[j].toBitVec)
    (code : CtrCodeLoaded (ctrAddress linked) s.mem) (literals : CtrLiteralsLoaded (ctrAddress linked) s.mem)
    (exec : ∀ r, s.mem.canExec (ctrRegion linked r).base (ctrRegion linked r).bytes = true)
    (observed : ∀ p, layout.observed p → (scope linked initial packet.size).protected p)
    (platform : PeerPlatform layout ordinary start initial)
    (view : VirtualState layout ready (ctrEntered linked s))
    (system : SystemRegistersAgree start ready) (rights : SamePermission initial s)
    (metadata : RAMFrame ordinary start ready) (tick : Nat) :
    let q := ctrEntered linked s
    let model := borrowedCtr linked q
    let events := wrapperSuccessEvents model
    ∃ nativeOut,
      CtrScheduledRun (ctrAddress linked) (noLogicalOutsideWrite (scope linked initial packet.size).protected)
        tick model events nativeOut ∧
      events.length ≤ 55 + expandBudget + wrapperXorBudget model ∧
      WrapperSuccessResult model nativeOut (maskingKey node) (maskInputValue packet.bytes).bytes ∧
      (restoreRights q nativeOut).pc = resumePC linked ctrSite ∧
      (restoreRights q nativeOut).reg 2 = s.reg 2 ∧
      EncodedByteList (restoreRights q nativeOut).mem (s.reg 13) (maskOutputValue packet.bytes node iv) ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → nativeOut.reg r = q.reg r) ∧
      (∀ p, ¬ (ctrLoan linked q).exclusive p → nativeOut.mem.read8 p = s.mem.read8 p) ∧
      (∀ group ∈ events, ∀ a ∈ group, CallAccess (ctrLoan linked q) (memoryEvent a)) ∧
      ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
        ∃ final asts, Discv5.SendWhoareyou.RISCV64.ObservedPath layout ordinary model ready peers asts final events ∧
          VirtualState layout final (restoreRights q nativeOut) ∧ SystemRegistersAgree ready final ∧
          RAMFrame ordinary ready final ∧ SamePermission initial (restoreRights q nativeOut) := by
  let q := ctrEntered linked s
  have inputAddress : q.reg 12 = s.reg 12 := entered_reg _ _ _ 12 (by decide)
  have outputAddress : q.reg 13 = s.reg 13 := entered_reg _ _ _ 13 (by decide)
  have keyAddress : q.reg 10 = s.reg 10 := entered_reg _ _ _ 10 (by decide)
  have counterAddress : q.reg 11 = s.reg 11 := entered_reg _ _ _ 11 (by decide)
  have stack : q.reg 2 = s.reg 2 := entered_reg _ _ _ 2 (by decide)
  have input : EncodedByteList q.mem (q.reg 12) (maskInputValue packet.bytes) := by
    rw [inputAddress]
    exact encoded
  have outputCapacity : wrapperOutputCapacity q = 520#64 := by
    change s.mem.read64 (q.reg 13#5) = _
    change q.reg 13#5 = s.reg 13#5 at outputAddress
    rw [outputAddress]
    exact capacity
  have desc := ctr_mask_descriptors input outputCapacity
  have ivData : ∀ j : Fin 16, q.mem.read8 (atByte (q.reg 11#5) j.val) = iv[j].toBitVec := by
    change q.reg 11#5 = s.reg 11#5 at counterAddress
    simpa only [counterAddress] using counter
  have keyData : ∀ j : Fin 16, q.mem.read8 (atByte (q.reg 10#5) j.val) = (maskingKey node)[j].toBitVec := by
    change q.reg 10#5 = s.reg 10#5 at keyAddress
    simpa only [keyAddress] using key
  obtain ⟨nativeOut, call, bound, result, gp, frame, grants, physical⟩ :=
    replay_ctr_wrapper entry (ctr_entered_regs regs) (ctr_readable_of_entry entry reads rights)
      desc (ctr_entered_pc linked s) (ctr_entered_link linked s).2 keyData (ctr_mask_input input)
      code literals exec observed platform view system rights metadata tick
  have output := ctr_mask_output desc ivData result
  rw [outputAddress] at output
  exact ⟨nativeOut, call, bound, result, result.link.trans (ctr_entered_link linked s).1,
    result.stack.trans stack, output, gp, frame, grants, physical⟩

end Discv5.PacketDecode.RISCV64
