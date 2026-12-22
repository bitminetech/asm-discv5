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
open Discv5.Imported.Secp256k1Verify.RISCV64
  (images fetchRegion linked_user_step linked_user_window scope)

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
theorem verifier_effectful_replay {base : Addr} {covered : Addr → Prop} {s serial initial t : CPU}
    {groups : List (List Access)} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entered : RegisterMachine}
    (run : Replay (images base) s groups serial) (code : Loaded (images base) s.mem)
    (within : ∀ r i, i < byteLength ((images base).bytes r) →
      covered ((images base).address r + BitVec.ofNat 64 i))
    (borrowed : ∀ group ∈ groups, ∀ a ∈ group, a.Within covered)
    (alignment : base.toNat % 2 = 0)
    (executable : ∀ r, initial.mem.canExec (fetchRegion base r).base (fetchRegion base r).bytes = true)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m t) (agree : BorrowAgreement covered s t)
    (system : SystemRegistersAgree entered m) (rights : SamePermission initial t)
    (metadata : RAMFrame ordinary entered m)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = groups.length) :
    ∃ actual final instructions, UserPeerTrace layout ordinary m peers groups instructions final ∧
      VirtualState layout final actual ∧ BorrowAgreement covered serial actual ∧ NativeEffects m final := by
  induction run generalizing m t peers with
  | nil =>
    cases peers with
    | nil => exact ⟨t, m, [], .nil _, view, agree, .refl _⟩
    | cons => simp at ticks
  | @step s out r op tail fetched permit rest ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer remaining =>
      let resumed := applyPeer m peer
      have stable := applyPeer_sys m peer
      have kept := applyPeer_frame m peer
      have projected := applyPeer_view view peer
      have access := op.accesses_agree agree
      have inside : ∀ a ∈ op.accesses s, a.Within covered := borrowed _ List.mem_cons_self
      have livePermit : (op.accesses t).all (Access.permitted t.mem) = true := by
        rw [← access]
        apply List.all_eq_true.mpr
        intro a member
        rw [← a.permitted_agrees s.mem t.mem covered agree.memory (inside a member)]
        exact List.all_eq_true.mp permit _ member
      have liveCode := live_code code agree within
      have liveFetch := (Images.fetch_agrees (images := images base) r agree (within r)).symm.trans fetched
      have imageExec : t.mem.canExec (fetchRegion base r).base (fetchRegion base r).bytes = true :=
        (allPerm_eq_of_perm (fun p => (rights p).symm) (·.x) _ _).trans (executable r)
      obtain ⟨aligned, fetchExec⟩ := linked_user_window liveFetch alignment imageExec
      obtain ⟨fetch, data⟩ := platform.ram resumed t (system.trans stable) rights (metadata.trans kept) projected
      have liveProfile := platform.native resumed (system.trans stable)
      obtain ⟨ast, next, retired, projectedOp, nextView, nextSystem, nextFrame, effects⟩ :=
        linked_user_step liveCode projected liveProfile
          (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC resumed _)))
          fetch (data _) liveFetch aligned fetchExec livePermit
      have ordinaryFrame := frame_widen nextFrame platform.ownsOrdinary
      have nextRights : SamePermission initial (op.step t) := fun p => (rights p).trans (op.permissions t p).symm
      obtain ⟨actual, final, instructions, ran, lastView, lastAgreement, endEffects⟩ :=
        ih (code.after_step permit) (fun e h => borrowed e (List.mem_cons_of_mem _ h)) nextView
          (op.step_agrees agree inside) ((system.trans stable).trans nextSystem) nextRights
          ((metadata.trans kept).trans ordinaryFrame) remaining (by simpa using ticks)
      rw [access]
      exact ⟨actual, final, ast :: instructions,
        .cons t op projected liveProfile fetch aligned fetchExec (data _) projectedOp retired nextView nextFrame effects ran,
        lastView, lastAgreement, ((applyPeer_effects m peer).trans effects).trans endEffects⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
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
  obtain ⟨_, actual, _, run, projected, agrees, effects⟩ :=
    verifier_effectful_replay replay context.loaded.geometry.loaded within
      (fun group member a included i fit => .inl (within_scope (borrowed group member a included) i fit))
      (context.loaded.geometry.executable .verify).align context.executable context.platform context.view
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
  have arrived := projected.regs.pc.trans (congrArg some (agrees.pc.symm.trans answer.pc))
  have ran := user_trace_first_return run rfl arrived (before replay)
  rw [(known.deterministic ran).2]
  exact effects

end Discv5.IDVerify.RISCV64
