import Proofs.Discv5IDVerifyRISCV64SupplierCertificates
import Proofs.Discv5IDVerifyRISCV64SupplierAccess
import ImportedProofs.Secp256k1Sign.LinuxRun

namespace Discv5.IDVerify.Supplier.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (within_scope allPerm_eq_of_perm)
open Crypto.ARM64.Imported (read8_of_cell)
open Discv5.Reseed.RISCV64
  (TranslatedMemory PeerWrite VirtualState SamePermission PeerPlatform NativeEffects applyPeer
    applyPeer_sys applyPeer_frame applyPeer_view applyPeer_effects frame_widen)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace only_fetch)

theorem Entry.fetch_inside {s t : CPU} {r : Image} {op : Crypto.X25519.Invert.RISCV64.Op}
    (h : Entry s) (fetched : (images s.pc).fetch r t = some op) : (linked s).Contains t.pc :=
  Supplier.RISCV64.fetch_inside h.imageRead.extent fetched

private theorem live_code {base : Addr} {s t : CPU} {covered : Addr → Prop}
    (code : Loaded (images base) s.mem) (same : BorrowAgreement covered s t)
    (within : ∀ r i, i < byteLength ((images base).bytes r) →
      covered ((images base).address r + BitVec.ofNat 64 i)) : Loaded (images base) t.mem where
  bytes r i hi := (congrArg UInt8.ofBitVec (read8_of_cell _
    (same.memory _ (within r i hi))).symm).trans (code.bytes r i hi)
  readOnly r i hi := by
    have before := code.readOnly r i hi
    dsimp only at before ⊢
    unfold Arm64.Memory.perm at before ⊢
    rw [← same.memory _ (within r i hi)]
    exact before

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem replay_in_user_mode {base : Addr} {covered : Addr → Prop} {s serial initial t : CPU}
    {groups : List (List Access)} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entered : RegisterMachine}
    (run : Replay (images base) s groups serial) (code : Loaded (images base) s.mem)
    (within : ∀ r i, i < byteLength ((images base).bytes r) →
      covered ((images base).address r + BitVec.ofNat 64 i))
    (borrowed : ∀ group ∈ groups, ∀ a ∈ group, a.Within covered)
    (alignment : base.toNat % 2 = 0)
    (executable : ∀ r, initial.mem.canExec (fetchRegion base r).base (fetchRegion base r).bytes = true)
    (seen : ∀ a, layout.observed a → covered a)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m t) (agree : BorrowAgreement covered s t)
    (system : SystemRegistersAgree entered m) (rights : SamePermission initial t)
    (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = groups.length) :
    ∃ actual final instructions, UserPeerTrace layout ordinary m peers groups instructions final ∧
      VirtualState layout final actual ∧ BorrowAgreement covered serial actual ∧ SystemRegistersAgree m final ∧
      RAMFrame ordinary m final ∧ SamePermission initial actual ∧ NativeEffects m final := by
  let schedule : MemorySchedule covered := ⟨fun _ cpu => cpu.mem, fun _ _ _ _ => rfl⟩
  obtain ⟨actual,planned,agreement⟩ := run.scheduled schedule 0 agree borrowed within
  have even (r : Image) : ((images base).address r).toNat % 2 = 0 := by
    have aligned := (image_fits base r).2
    rw [image_address, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨final,asts,trace,effects,projected,stable,frame,permissions⟩ :=
    (user_certificates base).run planned (live_code code agree within) (fun _ _ _ => rfl)
      within even executable seen
      platform view system rights metadata peers ticks
  exact ⟨actual,final,asts,trace,projected,agreement,stable,frame,permissions,effects⟩

end Discv5.IDVerify.Supplier.RISCV64
