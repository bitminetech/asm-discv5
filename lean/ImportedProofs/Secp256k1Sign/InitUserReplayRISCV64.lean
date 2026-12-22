import ImportedProofs.Secp256k1Sign.InitLinkedStepRISCV64
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserReplay
import ImportedProofs.Discv5ReseedRISCV64.Peer

namespace Discv5.Init.RISCV64.Expand

open Crypto.Secp256k1.Decompress.RISCV64
open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)

private theorem code_live {ι : Type} {family : Images ι} {s t : CPU} {P : Addr → Prop}
    (code : Loaded family s.mem) (agrees : BorrowAgreement P s t)
    (within : ∀ r i, i < byteLength (family.bytes r) →
      P (family.address r + BitVec.ofNat 64 i)) : Loaded family t.mem where
  bytes r i hi := (congrArg UInt8.ofBitVec (read8_of_cell _
    (agrees.memory _ (within r i hi))).symm).trans (code.bytes r i hi)
  readOnly r i hi := by
    have before := code.readOnly r i hi
    dsimp only at before ⊢
    unfold Arm64.Memory.perm at before ⊢
    rw [← agrees.memory _ (within r i hi)]
    exact before

set_option maxRecDepth 100000 in
theorem replay_in_user_mode_invariant {ι : Type} {family : Images ι} {P : Addr → Prop} {s out initial t : CPU}
    {events : List (List Access)} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entered : RegisterMachine}
    (cert : UserCertificates family)
    (run : Replay family s events out) (code : Loaded family s.mem)
    (schedule : MemorySchedule P) (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    (codeWithin : ∀ r i, i < byteLength (family.bytes r) →
      P (family.address r + BitVec.ofNat 64 i))
    (borrowed : ∀ group ∈ events, ∀ a ∈ group, a.Within P)
    (baseAligned : ∀ r, (family.address r).toNat % 2 = 0)
    (executable : ∀ r, initial.mem.canExec (family.address r) (byteLength (family.bytes r) + 2) = true)
    (seen : ∀ a, layout.observed a → P a)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m t) (agree : BorrowAgreement P s t)
    (system : SystemRegistersAgree entered m) (rights : SamePermission initial t)
    (metadata : RAMFrame ordinary entered m) (tick : Nat) (invariant : RegisterMachine → Prop)
    (guard : ∀ {used last}, Replay family s used last →
      ∀ machine, RegistersAgree machine last → invariant machine)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ actual final asts, UserPeerTrace layout ordinary m peers events asts final ∧
      VirtualState layout final actual ∧ BorrowAgreement P out actual ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ SamePermission initial actual ∧
      (∀ {taken asts endpoint}, PeerLocalPath layout ordinary m taken asts endpoint →
        taken <+: peers → invariant endpoint) := by
  have start : RegistersAgree m s := ⟨view.regs.pc.trans (congrArg some agree.pc.symm),
    fun r => (view.regs.gprs r).trans (congrArg some (by simp only [CPU.reg, agree.registers]))⟩
  induction run generalizing m t tick peers with
  | nil =>
    cases peers with
    | nil =>
      refine ⟨t, m, [], .nil _, view, agree, fun _ _ => rfl, RAMFrame.refl _ _, rights, ?_⟩
      intro taken sequence endpoint path prefixProof
      obtain ⟨rest, exhausted⟩ := prefixProof
      have empty : taken = [] := List.append_eq_nil_iff.mp exhausted |>.1
      subst taken
      cases path
      exact guard (.nil _) m start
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
      have liveFetch := (Images.fetch_agrees (images := family) r agrees (codeWithin r)).symm.trans fetched
      have cRights : SamePermission initial c :=
        fun p => (rights p).trans (scheduleRights tick t p)
      have imageExec : c.mem.canExec (family.address r) (byteLength (family.bytes r) + 2) = true :=
        (allPerm_eq_of_perm (fun p => (cRights p).symm) (·.x) _ _).trans (executable r)
      obtain ⟨aligned, fetchExec⟩ := linked_user_window cert liveFetch baseAligned imageExec
      obtain ⟨fetch, data⟩ := platform.ram resumed c
        (system.trans stable) cRights (metadata.trans kept) updated
      have liveProfile := platform.native resumed (system.trans stable)
      obtain ⟨ast, next, ran, projectedOp, nextView, nextSystem, nextFrame, effects⟩ :=
        linked_user_step cert liveCode updated liveProfile
          (platform.native _ ((system.trans stable).trans (SystemRegistersAgree.setNextPC resumed _)))
          fetch (data _) liveFetch aligned fetchExec livePermit
      have ordinaryFrame := frame_widen nextFrame platform.ownsOrdinary
      have nextRights : SamePermission initial (op.step c) :=
        fun p => (cRights p).trans (op.permissions c p).symm
      have agreement := op.step_agrees agrees inside
      have nativeRegisters : RegistersAgree next (op.step s) :=
        ⟨nextView.regs.pc.trans (congrArg some agreement.pc.symm),
          fun r => (nextView.regs.gprs r).trans (congrArg some (by simp only [CPU.reg, agreement.registers]))⟩
      obtain ⟨actual, final, asts, executed, after, finalAgree, finalSystem, finalFrame, finalRights, every⟩ :=
        ih (code.after_step permit) (fun e h => borrowed e (List.mem_cons_of_mem _ h)) nextView
          agreement ((system.trans stable).trans nextSystem)
          nextRights ((metadata.trans kept).trans ordinaryFrame) (tick + 1) (fun path machine av => guard (.step fetched permit path) machine av)
          remaining (by simpa using ticks) nativeRegisters
      rw [access]
      refine ⟨actual, final, ast :: asts, .cons c op updated liveProfile fetch aligned fetchExec (data _) projectedOp ran nextView nextFrame effects executed, after, finalAgree,
        (stable.trans nextSystem).trans finalSystem, (kept.trans ordinaryFrame).trans finalFrame, finalRights, ?_⟩
      intro taken instructions endpoint path prefixProof
      cases path with
      | nil => exact guard (.nil _) m start
      | @cons _ intermediate _ p ps instruction suffix step _ restPath =>
        obtain ⟨left, eq⟩ := prefixProof
        change p :: (ps ++ left) = peer :: remaining at eq
        obtain ⟨rfl, remainingEq⟩ := List.cons.inj eq
        have nextEq : intermediate = next := by
          have same := step.symm.trans ran
          cases same
          rfl
        subst intermediate
        exact every restPath ⟨left, remainingEq⟩

set_option maxRecDepth 100000 in
theorem replay_in_user_mode {ι : Type} {family : Images ι} {P : Addr → Prop} {s out initial t : CPU}
    {events : List (List Access)} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m entered : RegisterMachine}
    (cert : UserCertificates family)
    (run : Replay family s events out) (code : Loaded family s.mem)
    (schedule : MemorySchedule P) (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    (codeWithin : ∀ r i, i < byteLength (family.bytes r) →
      P (family.address r + BitVec.ofNat 64 i))
    (borrowed : ∀ group ∈ events, ∀ a ∈ group, a.Within P)
    (baseAligned : ∀ r, (family.address r).toNat % 2 = 0)
    (executable : ∀ r, initial.mem.canExec (family.address r) (byteLength (family.bytes r) + 2) = true)
    (seen : ∀ a, layout.observed a → P a)
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m t) (agree : BorrowAgreement P s t)
    (system : SystemRegistersAgree entered m) (rights : SamePermission initial t)
    (metadata : RAMFrame ordinary entered m) (tick : Nat)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ actual final asts, UserPeerTrace layout ordinary m peers events asts final ∧
      VirtualState layout final actual ∧ BorrowAgreement P out actual ∧
      SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧ SamePermission initial actual := by
  obtain ⟨actual, final, asts, traced, value, equivalent, system, frame, rights, _⟩ :=
    replay_in_user_mode_invariant cert run code schedule scheduleRights codeWithin borrowed baseAligned executable
      seen platform view agree system rights metadata tick (fun _ => True) (fun _ _ _ => trivial) peers ticks
  exact ⟨actual, final, asts, traced, value, equivalent, system, frame, rights⟩

end Discv5.Init.RISCV64.Expand
