import ImportedProofs.Secp256k1PublicKey.RISCV64.UserPeers
import ImportedProofs.Secp256k1PointMul.RISCV64.UserCertificates
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserCertificates

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.Linked (Replay Loaded Images)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_of_cell)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Secp256k1PointAffine.RISCV64 (UserPeerTrace)

private def serialSchedule : MemorySchedule (fun _ => True) where
  advance _ s := s.mem
  preserves _ _ _ _ := rfl

private theorem virtualTerminal {layout : TranslatedMemory} {m : RegisterMachine} {out actual : CPU}
    (view : VirtualState layout m actual) (agrees : BorrowAgreement (fun _ => True) out actual) :
    VirtualState layout m out := by
  refine ⟨⟨view.regs.pc.trans (congrArg some agrees.pc.symm), ?_⟩, ?_⟩
  · intro r
    exact (view.regs.gprs r).trans (congrArg some (congrArg (fun regs => ({out with regs := regs} : CPU).reg r) agrees.registers.symm))
  · intro p hp
    exact (view.ram p hp).trans (read8_of_cell _ (agrees.memory p trivial)).symm

private theorem serialRights {I : Type} {images : Images I} {s out : CPU} {events}
    (run : Replay images s events out) : SamePermission s out := by
  induction run with
  | nil => exact fun _ => rfl
  | @step s out r op tail fetched permit rest ih =>
    exact fun p => (op.permissions s p).symm.trans (ih p)

theorem wrapper_path {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m out : RegisterMachine} {peers events}
    (trace : WrapperPeerExecution layout ordinary m peers events out) :
    ∃ asts, PeerLocalPath layout ordinary m peers asts out := by
  induction trace with
  | nil => exact ⟨[], .nil _⟩
  | cons _ retired _ _ frame _ _ ih =>
    obtain ⟨asts, path⟩ := ih
    exact ⟨_ :: asts, .cons retired frame path⟩

open Secp256k1PointMul.RISCV64 in
theorem multiply_peers {base : Addr} {s out initial : CPU} {events : List (List Access)}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered m : RegisterMachine}
    (run : Replay (familyAt base) s events out) (code : Loaded (familyAt base) s.mem)
    (aligned : ∀ r, ((familyAt base).address r).toNat % 2 = 0)
    (executable : ∀ r, initial.mem.canExec (fetchRegion base r).base (fetchRegion base r).bytes = true)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ final asts, UserPeerTrace layout ordinary m peers events asts final ∧ VirtualState layout final out ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ SamePermission initial out := by
  obtain ⟨actual, final, asts, trace, next, agreement, sys, frame, _⟩ :=
    replay_in_user_mode (user_certificates base) run code serialSchedule (fun _ _ _ => rfl)
      (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) aligned executable (fun _ _ => trivial)
      platform view ⟨rfl, rfl, fun _ _ => rfl⟩ system rights metadata 0 peers ticks
  exact ⟨final, asts, trace, virtualTerminal next agreement, sys, frame,
    fun p => (rights p).trans (serialRights run p)⟩

open Secp256k1PointAffine.RISCV64 in
theorem affine_peers {base : Addr} {s out initial : CPU} {events : List (List Access)}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered m : RegisterMachine}
    (run : Replay (familyAt base) s events out) (code : Loaded (familyAt base) s.mem)
    (aligned : base.toNat % 2 = 0)
    (executable : ∀ r, initial.mem.canExec (codeRegion base r).base (codeRegion base r).bytes = true)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (rights : SamePermission initial s) (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ final asts, UserPeerTrace layout ordinary m peers events asts final ∧ VirtualState layout final out ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ SamePermission initial out := by
  obtain ⟨actual, final, asts, trace, next, agreement, sys, frame, _⟩ :=
    replay_in_user_mode (affine_user_certificates base) run code serialSchedule (fun _ _ _ => rfl)
      (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) aligned executable (fun _ _ => trivial)
      platform view ⟨rfl, rfl, fun _ _ => rfl⟩ system rights metadata 0 peers ticks
  exact ⟨final, asts, trace, virtualTerminal next agreement, sys, frame,
    fun p => (rights p).trans (serialRights run p)⟩

end Discv5.Imported.Secp256k1PublicKey.RISCV64
