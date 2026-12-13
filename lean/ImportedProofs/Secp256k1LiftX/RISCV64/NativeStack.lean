import ImportedProofs.Secp256k1LiftX.RISCV64.StackReturn

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Baseline (CallAccess)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

def NativeStackEndpoint (origin : Addr) (m : RegisterMachine) : Prop :=
  ∃ sp : Addr, readGpr m 2 = some sp ∧ origin.toNat - 512 ≤ sp.toNat ∧ sp.toNat ≤ origin.toNat ∧ sp.toNat % 16 = 0

/-- The stack window holds at every retirement boundary for any prefix of any
    admitted peer stream, measured in the Sail architectural register file. -/
theorem native_stack {s : CPU} (c : NativeCall s) :
    ∃ events : List (List Access), events.length ≤ stepBound ∧ c.follows events ∧ c.commonPrefix events ∧
      ∀ (peers : List (Option (PeerWrite c.layout c.ordinary))) (seen : List instruction) (endpoint : RegisterMachine),
        peers.length ≤ events.length → PeerLocalPath c.layout c.ordinary c.entry peers seen endpoint →
        NativeStackEndpoint (s.reg 2) endpoint := by
  let resources := c.resources
  obtain ⟨events, serial, path, result, bound, safe⟩ := serial_stack resources.in_view c.constants.in_view
  obtain ⟨physical, replay, effect, access⟩ := scoped_return_access path result
  have physicalSafe := safe.transfer (fun fetched => ⟨_, fetched⟩)
    (Discv5.Imported.Secp256k1PointAffine.RISCV64.view_octets (scope s) s) replay (unique_instruction resources)
  have allowed (group : List Access) (present : group ∈ events) (a : Access) (member : a ∈ group) :
      CallAccess c.parent (memoryEvent a) := by
    have own := access group present a member
    exact ⟨fun p h => c.loan.held p (own.1 p h), fun p h => c.loan.exclusive p (own.2.1 p h), own.2.2⟩
  have guarded {used last} (part : Replay (images s.pc) s used last) (machine : RegisterMachine)
      (agreement : RegistersAgree machine last) : NativeStackEndpoint (s.reg 2) machine :=
    ⟨last.reg 2, agreement.gprs 2,
      (physicalSafe.prefix_endpoint resources c.outside effect.pc part).numeric resources.stackSize resources.stackAligned⟩
  refine ⟨events, bound, native_from_serial resources replay effect access c.loan c.outside c.observed
    c.platform c.view c.schedule c.scheduleRights c.tick, ?_, ?_⟩
  · intro observed out run
    obtain ⟨pre, same⟩ := first_return_prefix resources c.outside replay effect.pc run
    exact ⟨pre, fun done => (same done).1⟩
  · intro peers seen endpoint length live
    let missing : List (Option (PeerWrite c.layout c.ordinary)) := List.replicate (events.length - peers.length) none
    have full : (peers ++ missing).length = events.length := by simp [missing, Nat.add_sub_of_le length]
    obtain ⟨_, _, _, _, _, _, _, _, _, all⟩ :=
      replay_in_user_mode_invariant (user_certificates s.pc) replay resources.ready.loaded c.schedule c.scheduleRights
        (fun r i h => c.loan.held _ (resources.code_held r i h))
        (fun group here a member => within_scope (allowed group here a member))
        resources.ready.executable.align resources.executable c.observed c.platform c.view (BorrowAgreement.refl _ _)
        (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) c.tick (NativeStackEndpoint (s.reg 2)) guarded
        (peers ++ missing) full
    exact all live ⟨missing, rfl⟩

end Discv5.Imported.Secp256k1LiftX.RISCV64
