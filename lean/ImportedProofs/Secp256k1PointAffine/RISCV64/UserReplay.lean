import ImportedProofs.Secp256k1PointAffine.RISCV64.UserGrants
import ImportedProofs.Discv5ReseedRISCV64.Peer

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

/-- Each Sail retirement is paired with the fetch and data observations of its
validated instruction on the live translated byte view. -/
inductive UserPeerTrace (layout : TranslatedMemory) (ordinary : Addr → Prop) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) →
    List (List Access) → List instruction → RegisterMachine → Prop where
  | nil (m) : UserPeerTrace layout ordinary m [] [] [] m
  | cons {before next final peer peers ast asts events} (s : CPU) (op : Op)
      (beforeView : VirtualState layout (applyPeer before peer) s)
      (profile : UserDecodeProfile (applyPeer before peer))
      (fetch : FetchAuthority layout (applyPeer before peer) s)
      (even : s.pc.toNat % 2 = 0)
      (executable : s.mem.canExec s.pc 4 = true)
      (data : VirtualData layout (setNextPC (applyPeer before peer) (s.advance op.width).pc) s)
      (decoded : callerInstruction (op.width, ast) = some op)
      (retired : stepScalar.run (applyPeer before peer) = .ok (some ast) next)
      (afterView : VirtualState layout next (op.step s))
      (frame : RAMFrame layout.owned (applyPeer before peer) next)
      (effects : NativeEffects (applyPeer before peer) next)
      (tail : UserPeerTrace layout ordinary next peers events asts final) :
      UserPeerTrace layout ordinary before (peer :: peers) (op.accesses s :: events) (ast :: asts) final

theorem UserPeerTrace.path {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m out : RegisterMachine} {peers events asts}
    (trace : UserPeerTrace layout ordinary m peers events asts out) :
    PeerLocalPath layout ordinary m peers asts out := by
  induction trace with
  | nil => exact .nil _
  | cons _ _ _ _ _ _ _ _ _ retired _ frame _ _ ih => exact .cons retired frame ih

theorem UserPeerTrace.native_loan {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m out : RegisterMachine} {peers events asts} {parent : BorrowScope}
    (trace : UserPeerTrace layout ordinary m peers events asts out)
    (seen : ∀ a, layout.observed a → parent.protected a)
    (owns : ∀ step ∈ events, ∀ a ∈ step, CallAccess parent (memoryEvent a)) :
    ∀ step ∈ events, ∀ a ∈ step, ∀ observed ∈ nativeObservation a, CallAccess parent (memoryEvent observed) := by
  induction trace with
  | nil => simp
  | cons s op _ _ fetch even executable _ _ _ _ _ _ _ ih =>
    intro step member a listed observed actual
    rcases List.mem_cons.mp member with rfl | later
    · exact user_step_loan seen fetch even executable (owns _ List.mem_cons_self) listed actual
    · exact ih (fun e eSeen => owns e (List.mem_cons_of_mem _ eSeen)) step later a listed observed actual

private theorem code_live {base : Addr} {s t : CPU} {P : Addr → Prop}
    (code : Loaded (familyAt base) s.mem) (agrees : BorrowAgreement P s t)
    (within : ∀ r i, i < byteLength ((familyAt base).bytes r) →
      P ((familyAt base).address r + BitVec.ofNat 64 i)) : Loaded (familyAt base) t.mem where
  bytes r i hi := (congrArg UInt8.ofBitVec (read8_of_cell _
    (agrees.memory _ (within r i hi))).symm).trans (code.bytes r i hi)
  readOnly r i hi := by
    have before := code.readOnly r i hi
    dsimp only at before ⊢
    unfold Arm64.Memory.perm at before ⊢
    rw [← agrees.memory _ (within r i hi)]
    exact before

set_option maxRecDepth 100000 in
theorem replay_in_user_mode {base : Addr} {P : Addr → Prop} {s out initial t : CPU}
    {events : List (List Access)} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entered : RegisterMachine} (cert : UserCertificates (familyAt base))
    (run : Replay (familyAt base) s events out) (code : Loaded (familyAt base) s.mem)
    (schedule : MemorySchedule P) (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    (codeWithin : ∀ r i, i < byteLength ((familyAt base).bytes r) →
      P ((familyAt base).address r + BitVec.ofNat 64 i))
    (borrowed : ∀ group ∈ events, ∀ a ∈ group, a.Within P)
    (baseAligned : base.toNat % 2 = 0)
    (executable : ∀ r, initial.mem.canExec (codeRegion base r).base (codeRegion base r).bytes = true)
    (seen : ∀ a, layout.observed a → P a)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m t) (agree : BorrowAgreement P s t)
    (system : SystemRegistersAgree entered m) (rights : SamePermission initial t)
    (metadata : RAMFrame ordinary entered m) (tick : Nat)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ actual final asts, UserPeerTrace layout ordinary m peers events asts final ∧
      VirtualState layout final actual ∧ BorrowAgreement P out actual ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ SamePermission initial actual := by
  induction run generalizing m t tick peers with
  | nil =>
    cases peers with
    | nil => exact ⟨t, m, [], .nil _, view, agree, fun _ _ => rfl, RAMFrame.refl _ _, rights⟩
    | cons => simp at ticks
  | @step s out r op tail fetched permit rest ih =>
    cases peers with
    | nil => simp at ticks
    | cons peer remaining =>
      let c := t.write (schedule.advance tick t)
      let resumed := applyPeer m peer
      have stable := applyPeer_sys m peer
      have kept := applyPeer_frame m peer
      have projected := applyPeer_view view peer
      have updated : VirtualState layout resumed c := by
        refine ⟨⟨projected.regs.pc, projected.regs.gprs⟩, ?_⟩
        intro a observed
        exact (projected.ram a observed).trans
          (read8_of_cell a (schedule.preserves tick t a (seen a observed)))
      have agrees : BorrowAgreement P s c := agree.trans ⟨rfl, rfl, schedule.preserves tick t⟩
      have access := op.accesses_agree agrees
      have inside : ∀ a ∈ op.accesses s, a.Within P := borrowed _ List.mem_cons_self
      have livePermit : (op.accesses c).all (Access.permitted c.mem) = true := by
        rw [← access]
        apply List.all_eq_true.mpr
        intro a member
        rw [← a.permitted_agrees s.mem c.mem P agrees.memory (inside a member)]
        exact List.all_eq_true.mp permit _ member
      have liveCode := code_live code agrees codeWithin
      have liveFetch := (Images.fetch_agrees (images := familyAt base) r agrees (codeWithin r)).symm.trans fetched
      have cRights : SamePermission initial c :=
        fun p => (rights p).trans (scheduleRights tick t p)
      have imageExec : c.mem.canExec (codeRegion base r).base (codeRegion base r).bytes = true :=
        (allPerm_eq_of_perm (fun p => (cRights p).symm) (·.x) _ _).trans (executable r)
      obtain ⟨aligned, fetchExec⟩ := user_fetch_window cert liveFetch baseAligned imageExec
      obtain ⟨fetch, data⟩ := platform.ram resumed c
        (system.trans stable) cRights (metadata.trans kept) updated
      have liveProfile := platform.native resumed (system.trans stable)
      obtain ⟨ast, next, ran, projectedOp, nextView, nextSystem, nextFrame, effects⟩ :=
        user_affine_step cert liveCode updated liveProfile
          (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC resumed _)))
          fetch (data _) liveFetch aligned fetchExec livePermit
      have ordinaryFrame := frame_widen nextFrame platform.ownsOrdinary
      have nextRights : SamePermission initial (op.step c) :=
        fun p => (cRights p).trans (op.permissions c p).symm
      obtain ⟨actual, final, asts, executed, after, finalAgree, finalSystem, finalFrame, finalRights⟩ :=
        ih (code.after_step permit) (fun e h => borrowed e (List.mem_cons_of_mem _ h)) nextView
          (op.step_agrees agrees inside) ((system.trans stable).trans nextSystem)
          nextRights ((metadata.trans kept).trans ordinaryFrame) (tick + 1) remaining (by simpa using ticks)
      rw [access]
      exact ⟨actual, final, ast :: asts, .cons c op updated liveProfile fetch aligned fetchExec (data _) projectedOp ran nextView nextFrame effects executed, after, finalAgree,
        (stable.trans nextSystem).trans finalSystem, (kept.trans ordinaryFrame).trans finalFrame, finalRights⟩

end Discv5.Imported.Secp256k1PointAffine.RISCV64
