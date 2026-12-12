import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentShort

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList gcmAD)
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerLocalPath PeerWrite SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 7500000

theorem staged_open_frames {linked : LinkedImage} {s g cpu : CPU} {packet : ByteList} {header : Header}
    (staged : CopyStaged linked s g cpu packet header) (kept : ∀ r, r = 3#5 ∨ r = 4#5 → g.reg r = s.reg r) :
    let child := enteredState linked .gcm (openPreparation linked cpu)
    (∀ p, (saveBuffer s).Contains p → child.mem.read8 p = (saveMemory s).read8 p) ∧
    (∀ p, ¬(wrapperStack s).Contains p → child.mem.read8 p = s.mem.read8 p) ∧
    (∀ r, r = 3#5 ∨ r = 4#5 → child.reg r = s.reg r) := by
  have mem : (enteredState linked .gcm (openPreparation linked cpu)).mem = cpu.mem :=
    (open_prepare_fields linked cpu).2.2.2.2.2.2.2
  refine ⟨fun p h => (congrArg (·.read8 p) mem).trans (staged.saves p h),
    fun p h => (congrArg (·.read8 p) mem).trans (staged.frame p h), ?_⟩
  intro r h
  have link : r ≠ 1 := by rcases h with rfl | rfl <;> decide
  have unchanged : (openPreparation linked cpu).reg r = cpu.reg r := by
    rcases h with rfl | rfl <;>
      exact open_prep_keeps_registers _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (entered_preserves_register _ _ _ r link).trans (unchanged.trans ((staged.reserved r h).trans (kept r h)))

theorem run_status_return {linked : LinkedImage} {s result : CPU} {packet : ByteList} {header : Header}
    {key : AES128Key} {capacity : Nat} (entry : ParentEntry linked s packet header key capacity)
    (post : OpenPost linked s result packet header key capacity) {layout : TranslatedMemory}
    {ordinary : Addr → Prop} {start m : RegisterMachine} (platform : PeerPlatform layout ordinary start s)
    (view : VirtualState layout m result) (sys : SystemRegistersAgree start m)
    (perms : SamePermission s result) (frame : RAMFrame ordinary start m)
    (schedule : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    ∃ (translated : RegisterMachine) (logicalMid out : CPU) (mid final : RegisterMachine),
      PeerLocalPath layout ordinary m (peerSpan schedule tick (statusSites linked result).length)
        ((statusSites linked result).map Site.instr) translated ∧
      ScheduledLocal layout ordinary linked (wrappedAddress linked) translated
        (peerSpan schedule (tick + (statusSites linked result).length) 14) (restore linked)
        (wrapperObservations (restoreRights s (translateNative result)) (restore linked)) mid ∧
      ScheduledLocal layout ordinary linked (wrappedAddress linked) mid
        [schedule (tick + (statusSites linked result).length + 14)] [finalReturnSite linked]
        (wrapperObservations logicalMid [finalReturnSite linked]) final ∧
      VirtualState layout final out ∧ SystemRegistersAgree start final ∧ RAMFrame ordinary start final ∧
      FinalResult linked s out packet header key capacity := by
  obtain ⟨translated, translation, after, sys₁, ram₁, _⟩ := post.statusPath.scheduled platform view sys perms frame
    (peerSpan schedule tick (statusSites linked result).length) (peerSpan_length _ _ _)
  obtain ⟨u,out,mid,final,running,ending,exited,sys₂,ram₂,abi,ret,bytes,perms⟩ :=
    run_return entry post.ready platform (restored_view after) (sys.trans sys₁) (frame.trans ram₁)
      schedule (tick + (statusSites linked result).length)
  have stable (p : Addr) : out.mem.read8 p = result.mem.read8 p := by
    rw [bytes]
    change (translateNative result).mem.read8 p = _
    rw [(translate_native_fields result).2.2.1]
  refine ⟨translated,u,out,mid,final,translation,running,ending,exited,sys₂,ram₂,abi,perms,ret.trans post.status,?_,?_⟩
  · intro v h
    obtain ⟨shape, within, encoded⟩ := post.value v h
    exact ⟨shape, within, encoded_from_bytes encoded shape within entry.messageAccess.valid (fun p _ => stable p)⟩
  · exact fun p hp hs ho => (stable p).trans (post.frame p hp hs ho)

#print axioms staged_open_frames
#print axioms run_status_return
end Discv5.MessageDecrypt.RISCV64
