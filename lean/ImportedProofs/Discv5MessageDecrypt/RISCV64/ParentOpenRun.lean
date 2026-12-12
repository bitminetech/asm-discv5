import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentCopyRun
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentOpenReady

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerLocalPath PeerWrite SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem open_site_count (linked : LinkedImage) : (beforeOpen linked).length = 5 := by
  cases linked <;> decide +kernel

theorem ready_open_registers {linked : LinkedImage} {s g cpu : CPU} {packet : ByteList} {header : Header}
    (staged : CopyStaged linked s g cpu packet header) :
    OpenRegisters linked s (enteredState linked .gcm (openPreparation linked cpu)) := by
  obtain ⟨_, sp, key, nonce, sealed, aad, output, _⟩ := open_prepare_fields linked cpu
  have keep (r : Reg) (h : r ≠ 1) := entered_preserves_register linked .gcm (openPreparation linked cpu) r h
  refine ⟨rfl, ?_, (keep _ (by decide)).trans (sp.trans staged.sp),
    (keep _ (by decide)).trans (key.trans staged.key), (keep _ (by decide)).trans ?_,
    (keep _ (by decide)).trans ?_, (keep _ (by decide)).trans ?_, (keep _ (by decide)).trans (output.trans staged.outPtr)⟩
  · change ((openPreparation linked cpu).put 1#5 (resumePC linked .gcm)).reg 1#5 = _
    simp
  · exact nonce.trans (congrArg (· + 16#64) staged.hdr)
  · rw [sealed, staged.sp, (stack_geometry s).2.1]
  · exact aad.trans (congrArg (· + 528#64) staged.hdr)

theorem run_open_entry {linked : LinkedImage} {s g cpu : CPU} {packet : ByteList} {header : Header}
    {key : AES128Key} {capacity : Nat} (entry : ParentEntry linked s packet header key capacity)
    (staged : CopyStaged linked s g cpu packet header) {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {start m : RegisterMachine} (platform : PeerPlatform layout ordinary start s)
    (view : VirtualState layout m cpu) (sys : SystemRegistersAgree start m)
    (ram : RAMFrame ordinary start m) (schedule : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    ∃ target entered,
      ScheduledLocal layout ordinary linked (wrappedAddress linked) m (peerSpan schedule tick 5)
        (beforeOpen linked) (wrapperObservations cpu (beforeOpen linked)) target ∧
      PeerLocalPath layout ordinary target [schedule (tick+5)] [(edge linked .gcm).instr] entered ∧
      let child := enteredState linked .gcm (openPreparation linked cpu)
      OpenRegisters linked s child ∧ GCMReached linked child packet header key capacity ∧
      VirtualState layout entered child ∧ SamePermission s child ∧
      SystemRegistersAgree start entered ∧ RAMFrame ordinary start entered := by
  let args := openPreparation linked cpu
  let child := enteredState linked .gcm args
  obtain ⟨path, atPC⟩ := open_prepare_executed staged.pc staged.loaded staged.executable
  obtain ⟨_, _, _, _, _, _, _, mem⟩ := open_prepare_fields linked cpu
  have perm : SamePermission s args := fun p => (staged.rights p).trans (path.permissions p)
  have load : WrapperLoaded linked (wrappedAddress linked) args.mem := mem.symm ▸ staged.loaded
  have exec : args.mem.canExec (wrappedAddress linked) extent = true := mem.symm ▸ staged.executable
  obtain ⟨target, prep, atTarget, sys₁, ram₁⟩ := path.scheduled platform view sys staged.rights ram
    (peerSpan schedule tick 5) ((peerSpan_length _ _ _).trans (open_site_count linked).symm)
  obtain ⟨entered, jump, atChild, sys₂, ram₂⟩ := native_scalar_edge platform .gcm atPC load exec
    atTarget (sys.trans sys₁) perm (ram.trans ram₁) (schedule (tick+5))
  have childMem : child.mem = cpu.mem := mem
  have had := ready_open_registers staged
  have childPerm : SamePermission s child := perm
  have reached := gcm_reached entry had (childMem.symm ▸ staged.sealed) childPerm
    (childMem.symm ▸ staged.eager) (childMem.symm ▸ staged.frame)
  exact ⟨target, entered, prep, jump, had, reached, atChild, childPerm,
    (sys.trans sys₁).trans sys₂, (ram.trans ram₁).trans ram₂⟩

#print axioms run_open_entry
end Discv5.MessageDecrypt.RISCV64
