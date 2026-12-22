import ImportedProofs.Discv5ENRDecode.RISCV64.Live
import ImportedProofs.Secp256k1Decompress.RISCV64.Baseline

namespace Discv5.ENRDecode.RISCV64.Point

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
open Discv5.Imported.Secp256k1Decompress.RISCV64
  (images fetchRegion linked_user_step linked_user_window scope platform_registers)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem effectful_replay {base : Addr} {s serial initial : CPU}
    {groups : List (List Access)} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entered : RegisterMachine}
    (run : Replay (images base) s groups serial) (code : Loaded (images base) s.mem)
    (alignment : base.toNat % 2 = 0)
    (executable : ∀ r, initial.mem.canExec (fetchRegion base r).base (fetchRegion base r).bytes = true)
    (platform : PeerPlatform layout ordinary entered initial)
    (here : Live layout ordinary entered initial m s)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = groups.length) :
    ∃ final instructions, UserPeerTrace layout ordinary m peers groups instructions final ∧
      Live layout ordinary entered initial final serial ∧ NativeEffects m final := by
  induction run generalizing m peers with
  | nil =>
    cases peers with
    | nil => exact ⟨m, [], .nil _, here, .refl _⟩
    | cons => simp at ticks
  | @step s out r op tail fetched permit rest ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer remaining =>
      let resumed := applyPeer m peer
      have stable := here.system.trans (applyPeer_sys m peer)
      have kept := here.frame.trans (applyPeer_frame m peer)
      have projected := applyPeer_view here.view peer
      have imageExec : s.mem.canExec (fetchRegion base r).base (fetchRegion base r).bytes = true :=
        (allPerm_eq_of_perm (fun p => (here.perms p).symm) (·.x) _ _).trans (executable r)
      obtain ⟨aligned, fetchExec⟩ := linked_user_window fetched alignment imageExec
      obtain ⟨fetch, data⟩ := platform.ram resumed s stable here.perms kept projected
      have liveProfile := platform.native resumed stable
      obtain ⟨ast, next, retired, projectedOp, nextView, nextSystem, nextFrame, effects⟩ :=
        linked_user_step code projected liveProfile
          (platform.native _ (stable.trans (SystemRegistersAgree.setNextPC resumed _)))
          fetch (data _) fetched aligned fetchExec permit
      have ordinaryFrame := frame_widen nextFrame platform.ownsOrdinary
      have nextRights : SamePermission initial (op.step s) :=
        fun p => (here.perms p).trans (op.permissions s p).symm
      have effect := (applyPeer_effects m peer).trans effects
      obtain ⟨final, instructions, ran, last, endEffects⟩ :=
        ih (code.after_step permit) ⟨nextView, stable.trans nextSystem, kept.trans ordinaryFrame,
          here.effects.trans effect, nextRights, here.fixed.trans
            (fun r h => platform_registers (.step fetched permit (.nil _)) code r h)⟩ remaining (by simpa using ticks)
      exact ⟨final, ast :: instructions,
        .cons s op projected liveProfile fetch aligned fetchExec (data _) projectedOp retired nextView nextFrame effects ran,
        last, effect.trans endEffects⟩

end Discv5.ENRDecode.RISCV64.Point
