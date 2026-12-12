import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentOpenEntry

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (RegisterMachine SystemRegistersAgree)
open Crypto.Reference (AES128Key ByteList gcmAD)
open Crypto.Baseline (CallAccess)
open Crypto.AES128GCMAD.RISCV64 (outputBuffer callStack)
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform PeerLocalPath VirtualState SamePermission PeerWrite)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

theorem rebase_platform {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {start current : RegisterMachine} {initial cpu : CPU} (platform : PeerPlatform layout ordinary start initial)
    (system : SystemRegistersAgree start current) (permission : SamePermission initial cpu)
    (physical : RAMFrame ordinary start current) :
    PeerPlatform layout ordinary current cpu := by
  refine ⟨fun m sys => platform.native m (system.trans sys), platform.ownsOrdinary, ?_⟩
  intro m s sys same mem view
  exact platform.ram m s (system.trans sys) (fun a => (permission a).trans (same a))
    (physical.trans mem) view

def noLogicalOutsideWrite (P : Addr → Prop) : MemorySchedule P :=
  ⟨fun _ cpu => cpu.mem, fun _ _ _ _ => rfl⟩

theorem restored_view {layout : TranslatedMemory} {m : RegisterMachine} {initial current : CPU}
    (view : VirtualState layout m current) :
    VirtualState layout m (restoreRights initial current) :=
  ⟨⟨view.regs.pc, view.regs.gprs⟩, view.ram⟩

theorem call_native_open {linked : LinkedImage} {s cpu : CPU} {packet : ByteList}
    {header : Header} {key : AES128Key} {capacity : Nat}
    (entry : ParentEntry linked s packet header key capacity) (regs : OpenRegisters linked s cpu)
    (ready : GCMReached linked cpu packet header key capacity)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
    (platform : PeerPlatform layout ordinary start s)
    (view : VirtualState layout m cpu) (system : SystemRegistersAgree start m)
    (permission : SamePermission s cpu) (physical : RAMFrame ordinary start m)
    (observed : ∀ p, layout.observed p → (parentScope linked s packet capacity).protected p) (tick : Nat) :
    ∃ (call : Open.Invocation (gcmBase linked)) (events : List (List Access)),
      call.cpu = borrowedOpenCPU linked cpu capacity ∧ call.inputExtent = 1304 ∧ call.aadExtent = 536 ∧
      call.outputExtent = capacity ∧ call.key = key ∧ call.iv = header.nonce ∧
      call.sealed = sealedList packet.bytes header ∧ call.associated = associatedList header ∧
      call.reference = gcmAD key header.nonce (sealedList packet.bytes header) (associatedList header) capacity ∧
      Open.InvocationTrace call events ∧ events.length ≤ Open.budget call ∧
      (∀ group ∈ events, ∀ a ∈ group, ∀ e ∈ Discv5.Reseed.RISCV64.nativeObservation a,
        CallAccess call.scope (memoryEvent e)) ∧
      ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
        ∃ modelOut out final asts, PeerLocalPath layout ordinary m peers asts final ∧
          Open.UserOpenResult call layout ordinary m final modelOut ∧
          out = restoreRights cpu modelOut ∧ VirtualState layout final out ∧ SamePermission s out ∧
          (∀ p, (parentScope linked s packet capacity).protected p → ¬(callStack call.cpu).Contains p →
            ¬call.written.Contains p → out.mem.read8 p = cpu.mem.read8 p) := by
  obtain ⟨call, exactCPU, inputExtent, aadExtent, outputExtent, callKey, callNonce, sealed, aad⟩ :=
    open_prepared entry regs ready
  have scope : call.scope = gcmLoan linked cpu capacity := by
    rw [Open.Invocation.scope, exactCPU, inputExtent, aadExtent, outputExtent]
    rfl
  have ref : call.reference = gcmAD key header.nonce (sealedList packet.bytes header)
      (associatedList header) capacity := by
    unfold Open.Invocation.reference
    rw [callKey, callNonce, sealed, aad, exactCPU]
    have h : wrapperOutputCapacity (borrowedOpenCPU linked cpu capacity) = wrapperOutputCapacity cpu := rfl
    rw [h, ready.capacityValue]
  have held := (child_scope_geometry entry regs).1
  have covers : ∀ p, call.scope.protected p → (parentScope linked s packet capacity).protected p := by
    rw [scope]
    exact held
  have rebased := rebase_platform platform system permission physical
  have child : PeerPlatform layout ordinary m call.cpu := exactCPU.symm ▸ child_platform rebased
  have state : VirtualState layout m call.cpu := exactCPU.symm ▸ child_virtual_state view
  obtain ⟨events, timing, bound, access, run⟩ := Open.gcm_open_in_user_scope call covers
    (noLogicalOutsideWrite _) (by intros; intro p; rfl) observed child state tick
  refine ⟨call, events, exactCPU, inputExtent, aadExtent, outputExtent, callKey, callNonce, sealed, aad,
    ref, timing, bound, access, ?_⟩
  intro peers eq
  obtain ⟨out, final, asts, path, result, frame⟩ := run peers eq
  refine ⟨out, restoreRights cpu out, final, asts, path, result, rfl, restored_view result.view,
    fun p => (permission p).trans (restore_permission cpu out p), ?_⟩
  intro p h offStack offWrite
  have bytes := Crypto.ARM64.Imported.read8_of_cell p (frame p h offStack offWrite)
  rw [exactCPU] at bytes
  exact bytes

#print axioms call_native_open
end Discv5.MessageDecrypt.RISCV64
