import Proofs.Discv5IDVerifyRISCV64FirstReturn

namespace Discv5.IDVerify.RISCV64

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
open Discv5.IDVerify.Supplier.RISCV64
  (images fetchRegion replay_in_user_mode scope)

theorem VerifierReplayContext.effects {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m final : RegisterMachine} {initial callee : CPU} {groups : List (List Access)}
    (context : VerifierReplayContext layout ordinary entered m initial callee)
    (env : Nat → Option (PeerWrite layout ordinary))
    (known : PhysicalFirstReturn env (callee.reg 1) 0 m groups.length final) :
    NativeEffects m final := by
  obtain ⟨serial, events, replay, answer, _, borrowed⟩ := context.loaded.serial_owned context.curve
  let covered (p : Addr) := (scope callee).protected p ∨ layout.observed p
  have within (r) (i : Nat) (hi : i < byteLength ((images callee.pc).bytes r)) :
      covered ((images callee.pc).address r + BitVec.ofNat 64 i) :=
    .inl (.inl (.inl (context.loaded.geometry.code_within r i (by
      change i < byteLength ((images callee.pc).bytes r) + 2
      omega))))
  obtain ⟨_, actual, _, run, projected, agrees, _, _, _, effects⟩ :=
    replay_in_user_mode replay context.loaded.geometry.loaded within
      (fun group member a included i fit => .inl (within_scope (borrowed group member a included) i fit))
      (context.loaded.geometry.executable .main).align context.executable (fun _ h => .inr h) context.platform context.view
      (BorrowAgreement.refl covered callee) context.system context.rights context.metadata
      (peerWindow env 0 events.length) (peerWindow_length ..)
  have before {s out : CPU} {events : List (List Access)}
      (walk : Replay (images callee.pc) s events out) :
      ∀ group ∈ events, ∀ width, Access.fetch (callee.reg 1) width ∉ group := by
    induction walk with
    | nil => simp
    | @step before after r op rest fetched _ _ ih =>
      intro group member width continuation
      rcases List.mem_cons.mp member with rfl | later
      · obtain ⟨pc, _⟩ := only_fetch continuation
        have inside := context.loaded.geometry.fetch_inside fetched
        rw [← pc] at inside
        exact context.loaded.geometry.outLink inside
      · exact ih group later width continuation
  have arrived := projected.regs.pc.trans (congrArg some (agrees.pc.symm.trans answer.result.pc))
  have ran := user_trace_first_return run rfl arrived (before replay)
  rw [(known.deterministic ran).2]
  exact effects

end Discv5.IDVerify.RISCV64
