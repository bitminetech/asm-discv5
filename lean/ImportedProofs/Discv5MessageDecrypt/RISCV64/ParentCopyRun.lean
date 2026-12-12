import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentCopyStaged

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerLocalPath PeerWrite SamePermission
  ScheduledCopyPath)
open Discv5.Copy.RISCV64 (Placement publicTrace)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def copyTicks (packet : ByteList) (header : Header) : Nat := 7 * (sealed packet.bytes header).size + 2

theorem before_copy_site_count (linked : LinkedImage) : (beforeCopy linked).length = 11 := by
  cases linked <;> decide +kernel

theorem run_copy_stage {linked : LinkedImage} {s t g args : CPU} {packet : ByteList} {header : Header}
    {key : AES128Key} {capacity : Nat} (entry : ParentEntry linked s packet header key capacity)
    (gate : ParentGate linked s t g packet header) (prepared : CopyReady linked s g args packet header)
    (enough : 17 ≤ (sealed packet.bytes header).size) {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {placement : Placement} {start m : RegisterMachine}
    (deployment : CopyDeployment layout ordinary placement linked s start)
    (platform : PeerPlatform layout ordinary start s)
    (view : VirtualState layout m g) (sys : SystemRegistersAgree start m)
    (perm : SamePermission s g) (ram : RAMFrame ordinary start m)
    (schedule : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    ∃ target entered final out prepTrace,
      ScheduledLocal layout ordinary linked (wrappedAddress linked) m (peerSpan schedule tick 11)
        (beforeCopy linked) prepTrace target ∧
      PeerLocalPath layout ordinary target [schedule (tick+11)] [(edge linked .copy).instr] entered ∧
      ScheduledCopyPath layout ordinary (destination linked .copy) entered
        (peerSpan schedule (tick+12) (copyTicks packet header))
        (publicTrace (destination linked .copy) (sealed packet.bytes header).size
          (args.reg 10#5) (args.reg 11#5)) final ∧
      CopyStaged linked s g out packet header ∧ VirtualState layout final out ∧
      SystemRegistersAgree start final ∧ RAMFrame ordinary start final ∧
      prepTrace = wrapperObservations g (beforeCopy linked) := by
  obtain ⟨target, localRun, atTarget, sys₁, ram₁⟩ :=
    prepared.path.scheduled platform view sys perm ram (peerSpan schedule tick 11)
      ((peerSpan_length _ _ _).trans (before_copy_site_count linked).symm)
  have rights : SamePermission s args := fun p => (perm p).trans (prepared.path.permissions p)
  obtain ⟨entered, jump, atCopy, sys₂, ram₂⟩ := native_scalar_edge platform .copy prepared.pc
    prepared.loaded prepared.executable atTarget (sys.trans sys₁) rights (ram.trans ram₁) (schedule (tick+11))
  have finite : (args.reg 12).toNat ≤ 1280 := by
    change (args.reg 12#5).toNat ≤ 1280
    rw [prepared.length]
    obtain ⟨_, _, decoded⟩ := entry.matched
    have := decoded.sealed_size.2
    omega
  have enough' : 17 ≤ (args.reg 12).toNat := by change 17 ≤ (args.reg 12#5).toNat; rwa [prepared.length]
  have grant := deployment.child entered args atCopy ((sys.trans sys₁).trans sys₂)
    ((ram.trans ram₁).trans ram₂) prepared.stack prepared.destination prepared.source finite enough'
  let c := copyEntered linked args
  have count : (c.reg 12).toNat = (sealed packet.bytes header).size := by
    change ((enteredState linked .copy args).reg 12#5).toNat = _
    rw [entered_preserves_register _ _ _ _ (by decide), prepared.length]
  obtain ⟨out, final, copy, result⟩ := call_linked_copy grant atCopy deployment.physical platform.ownsOrdinary
    (peerSpan schedule (tick+12) (copyTicks packet header)) (by rw [peerSpan_length, copyTicks, count])
  have copyDst : c.reg 10 = args.reg 10#5 := entered_preserves_register _ _ _ _ (by decide)
  have copySrc : c.reg 11 = args.reg 11#5 := entered_preserves_register _ _ _ _ (by decide)
  rw [count, copyDst, copySrc] at copy
  obtain ⟨staged, finalView⟩ := after_linked_copy entry gate prepared result
  exact ⟨target, entered, final, restoreRights s out, _, localRun, jump, copy, staged, finalView,
    ((sys.trans sys₁).trans sys₂).trans result.system, ((ram.trans ram₁).trans ram₂).trans result.physical, rfl⟩

#print axioms run_copy_stage
end Discv5.MessageDecrypt.RISCV64
