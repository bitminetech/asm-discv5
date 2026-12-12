import ImportedProofs.Discv5PacketDecode.ARM64.Platform

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (DataRace)
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)
open Crypto.ChaCha20.ARM64 (execute)

theorem native_globals {Image : Type} {image : Image → Program} {s t : State}
    {events : List InstructionObservation} (run : LinkedExecution image s events t) :
    GlobalTail t = GlobalTail s := by
  induction run with
  | nil => rfl
  | @step before _ op _ _ allowed _ _ _ later ih =>
    have update : GlobalTail (execute op before) = GlobalTail before := by
      cases allowed with
      | localStep recognized =>
        exact (Crypto.Poly1305.ARM64.local_interleaving (fun _ => True) _ recognized before before rfl
          (fun _ _ => rfl) (fun _ _ _ _ => trivial) later.first_running).2.2
      | call => rfl
      | pure effect => exact effect.keepsPlatform before
    exact ih.trans update

theorem Entry.serial_effects {base copy ctr loadBE calls s t events packet nodeId}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (run : Completed base copy ctr loadBE calls s t events) :
    RegisterFrame platformReserved s t ∧ GlobalTail t = GlobalTail s ∧
      (∀ p, t.mem.perm p = s.mem.perm p) ∧
      ∀ e ∈ events, (∀ p, ¬(observedAccessEvent e).releases p) ∧
        (∀ p, ¬(observedAccessEvent e).changesProtection p) :=
  ⟨execution_platform entry.relocations run.native, native_globals run.native, run.native.keeps_permissions,
    fun _ _ => ⟨fun _ => id, fun _ => id⟩⟩

theorem Entry.serial_correct {base copy ctr loadBE calls s t events packet nodeId}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (copyPlaced : (⟨copy, 48⟩ : Crypto.Baseline.Region).Disjoint (imageRegion base))
    (bePlaced : (⟨loadBE, 32⟩ : Crypto.Baseline.Region).Disjoint (imageRegion base))
    (run : Completed base copy ctr loadBE calls s t events) :
    CompletedResult s t (reference nodeId packet.bytes) ∧ events.length ≤ decodeBudget packet ∧
      ∀ e ∈ events, Crypto.Baseline.CallAccess (scope base copy ctr loadBE s packet.size)
        (observedAccessEvent e) := by
  obtain ⟨out, trace, _, length, result, accesses, unique⟩ := entry.completed copyPlaced bePlaced
  obtain ⟨rfl, rfl⟩ := unique _ _ run
  exact ⟨result, length, accesses⟩

end Discv5.PacketDecode.ARM64
