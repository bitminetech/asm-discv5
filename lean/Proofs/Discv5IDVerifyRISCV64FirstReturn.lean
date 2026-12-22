import Proofs.Discv5IDVerifyRISCV64Schedule
import Proofs.Discv5IDVerifyRISCV64VerifyReplay
import ImportedProofs.Secp256k1Verify.RISCV64.PublicAccepted

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Keccak256 (byteLength)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite VirtualState applyPeer PeerPlatform SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (only_fetch replay_transport view_scoped view_octets view_rights)
open Discv5.Imported.Secp256k1Verify.RISCV64 (CallableEntry CurveConstants fetchRegion images scope
  SamePublic replay_in_user_mode borrowedView)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)

private theorem fetch_access (op : Crypto.X25519.Invert.RISCV64.Op) (s : CPU) : Access.fetch s.pc op.width ∈ op.accesses s := by
  cases op with
  | shiftRight => simp [Crypto.X25519.Invert.RISCV64.Op.accesses, Crypto.X25519.Invert.RISCV64.Op.width]
  | core inner =>
    cases inner with
    | core poly => exact Crypto.Poly1305.RISCV64.sail_head_fetch poly s
    | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => simp [Crypto.X25519.Invert.RISCV64.Op.accesses, Crypto.X25519.Invert.RISCV64.Op.width,
        Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.width]

inductive PhysicalFirstReturn {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (env : Nat → Option (PeerWrite layout ordinary)) (continuation : Addr) :
    Nat → RegisterMachine → Nat → RegisterMachine → Prop where
  | done {tick m} (arrived : m.regs.get? .PC = some continuation) :
    PhysicalFirstReturn env continuation tick m 0 m
  | next {tick count m next final ast} (before : m.regs.get? .PC ≠ some continuation)
      (retired : stepScalar.run (applyPeer m (env tick)) = .ok (some ast) next)
      (rest : PhysicalFirstReturn env continuation (tick + 1) next count final) :
    PhysicalFirstReturn env continuation tick m (count + 1) final

theorem PhysicalFirstReturn.deterministic {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {env : Nat → Option (PeerWrite layout ordinary)} {continuation : Addr} {tick : Nat}
    {start left right : RegisterMachine} {a b : Nat}
    (first : PhysicalFirstReturn env continuation tick start a left)
    (second : PhysicalFirstReturn env continuation tick start b right) :
    a = b ∧ left = right := by
  induction first generalizing b right with
  | done reached =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next outside => exact (outside reached).elim
  | next outside retired _ ih =>
    cases second with
    | done reached => exact (outside reached).elim
    | next _ other rest =>
      have same := (EStateM.Result.ok.inj (retired.symm.trans other)).2
      cases same
      obtain ⟨count, finish⟩ := ih rest
      exact ⟨congrArg (· + 1) count, finish⟩

theorem user_trace_first_return {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {env : Nat → Option (PeerWrite layout ordinary)} {continuation : Addr} {tick : Nat}
    {m final : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))}
    {groups : List (List Access)} {instructions : List instruction}
    (ran : UserPeerTrace layout ordinary m peers groups instructions final)
    (schedule : peers = peerWindow env tick groups.length)
    (arrived : final.regs.get? .PC = some continuation)
    (earliest : ∀ group ∈ groups, ∀ width, Access.fetch continuation width ∉ group) :
    PhysicalFirstReturn env continuation tick m groups.length final := by
  induction ran generalizing tick with
  | nil => exact .done arrived
  | @cons start next final peer peers ast asts groups s op view profile fetch _aligned executable data parsed retired after frame _ rest ih =>
    have window : peerWindow env tick ((op.accesses s :: groups).length) =
        env tick :: peerWindow env (tick + 1) groups.length := by
      simp only [peerWindow, List.length_cons, List.range'_succ, List.map_cons]
    rw [window] at schedule
    obtain ⟨first, later⟩ := List.cons.inj schedule
    subst peer
    have pc : start.regs.get? .PC = some s.pc := by
      simpa only [show (applyPeer start (env tick)).regs = start.regs by cases env tick <;> rfl]
        using view.regs.pc
    have outside : start.regs.get? .PC ≠ some continuation := by
      intro atReturn
      have same := Option.some.inj (pc.symm.trans atReturn)
      exact earliest _ List.mem_cons_self op.width (same ▸ fetch_access op s)
    exact .next outside retired (ih later arrived (fun group listed => earliest group (List.mem_cons_of_mem _ listed)))

structure VerifierReplayContext (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (entered m : RegisterMachine) (initial callee : CPU) : Prop where
  loaded : CallableEntry callee
  curve : CurveConstants callee
  executable : ∀ r, initial.mem.canExec (fetchRegion callee.pc r).base (fetchRegion callee.pc r).bytes = true
  platform : PeerPlatform layout ordinary entered initial
  view : VirtualState layout m callee
  system : SystemRegistersAgree entered m
  rights : SamePermission initial callee
  metadata : RAMFrame ordinary entered m
  physicalScope : ∀ a, (scope callee).protected a → layout.observed a

theorem VerifierReplayContext.first_return {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m : RegisterMachine} {initial callee serial : CPU} {events : List (List Access)}
    (context : VerifierReplayContext layout ordinary entered m initial callee)
    (path : Linked.Replay (images callee.pc) callee events serial) (stop : serial.pc = callee.reg 1)
    (access : ∀ group ∈ events, ∀ a ∈ group, CallAccess (scope callee) (memoryEvent a))
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    ∃ final instructions, UserPeerTrace layout ordinary m (peerWindow env tick events.length) events instructions final ∧
      PhysicalFirstReturn env (callee.reg 1) tick m events.length final := by
  let covered (p : Addr) := (scope callee).protected p ∨ layout.observed p
  let idle : MemorySchedule covered := ⟨fun _ cpu => cpu.mem, fun _ _ _ _ => rfl⟩
  have within (r) (i : Nat) (hi : i < byteLength ((images callee.pc).bytes r)) :
      covered ((images callee.pc).address r + BitVec.ofNat 64 i) :=
    .inl (.inl (.inl (context.loaded.geometry.code_within r i (by
      change i < byteLength ((images callee.pc).bytes r) + 2
      omega))))
  obtain ⟨actual, final, instructions, trace, projected, agrees, _, _, _⟩ :=
    replay_in_user_mode path context.loaded.geometry.loaded idle (fun _ _ _ => rfl) within
      (fun group member a included i fit => .inl (within_scope (access group member a included) i fit))
      (context.loaded.geometry.executable .verify).align context.executable
      (fun _ seen => .inr seen) context.platform context.view (BorrowAgreement.refl covered callee)
      context.system context.rights context.metadata tick (peerWindow env tick events.length) (peerWindow_length ..)
  have beforeContinuation {s out : CPU} {events : List (List Access)}
      (walk : Linked.Replay (images callee.pc) s events out) :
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
  have arrived := projected.regs.pc.trans (congrArg some (agrees.pc.symm.trans stop))
  exact ⟨final, instructions, trace, user_trace_first_return trace rfl arrived (beforeContinuation path)⟩

private theorem curve_in_view {s : CPU} (curve : CurveConstants s) : CurveConstants (borrowedView s) :=
  ⟨curve.orderValue, curve.orderInverse, curve.orderOne, curve.orderR2, curve.orderExponent,
    curve.halfOrderValue, curve.gx, curve.gy, curve.fieldOne, curve.b3, curve.affineExponent,
    curve.fieldModulus, curve.fieldInverse, curve.fieldRadixSquare⟩

theorem VerifierReplayContext.paired {layoutA layoutB : TranslatedMemory} {ordinaryA ordinaryB : Addr → Prop}
    {enteredA enteredB machineA machineB : RegisterMachine} {initA initB calleeA calleeB : CPU}
    (left : VerifierReplayContext layoutA ordinaryA enteredA machineA initA calleeA)
    (right : VerifierReplayContext layoutB ordinaryB enteredB machineB initB calleeB)
    (same : SamePublic calleeA calleeB)
    (envA : Nat → Option (PeerWrite layoutA ordinaryA)) (envB : Nat → Option (PeerWrite layoutB ordinaryB))
    (tickA tickB : Nat) :
    ∃ groups finalA finalB instructionsA instructionsB,
      UserPeerTrace layoutA ordinaryA machineA (peerWindow envA tickA groups.length) groups instructionsA finalA ∧
      UserPeerTrace layoutB ordinaryB machineB (peerWindow envB tickB groups.length) groups instructionsB finalB ∧
      PhysicalFirstReturn envA (calleeA.reg 1) tickA machineA groups.length finalA ∧
      PhysicalFirstReturn envB (calleeB.reg 1) tickB machineB groups.length finalB ∧
      VerifierObserved layoutA groups ∧ VerifierObserved layoutB groups := by
  obtain ⟨events, _, _, p, q, pcA, pcB⟩ :=
    same.in_view.serial left.loaded.in_view right.loaded.in_view (curve_in_view left.curve) (curve_in_view right.curve)
  have ownedA := p.borrowed_accesses (view_scoped (scope calleeA) calleeA)
  have ownedB := q.borrowed_accesses (view_scoped (scope calleeB) calleeB)
  obtain ⟨_, runA, agreeA⟩ := replay_transport p (view_octets (scope calleeA) calleeA) (view_rights (scope calleeA) calleeA)
  obtain ⟨_, runB, agreeB⟩ := replay_transport q (view_octets (scope calleeB) calleeB) (view_rights (scope calleeB) calleeB)
  obtain ⟨finalA, instructionsA, pathA, returnA⟩ := left.first_return runA (agreeA.pc.symm.trans pcA) ownedA envA tickA
  obtain ⟨finalB, instructionsB, pathB, returnB⟩ := right.first_return runB (agreeB.pc.symm.trans pcB) ownedB envB tickB
  exact ⟨events, finalA, finalB, instructionsA, instructionsB, pathA, pathB, returnA, returnB,
    verifier_observed pathA left.physicalScope ownedA, verifier_observed pathB right.physicalScope ownedB⟩

theorem user_trace_rejoin {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {env : Nat → Option (PeerWrite layout ordinary)} {continuation : Addr}
    {m final alternate : RegisterMachine} {groups changed : List (List Access)} {instructions : List instruction}
    (original : UserPeerTrace layout ordinary m ((List.range groups.length).map env) groups instructions final)
    (arrived : final.regs.get? .PC = some continuation)
    (earliest : ∀ group ∈ groups, ∀ width, Access.fetch continuation width ∉ group)
    (other : PhysicalFirstReturn env continuation 0 m changed.length alternate) :
    changed.length = groups.length ∧ alternate = final :=
  other.deterministic (user_trace_first_return original
    (by simp only [peerWindow, List.range_eq_range']) arrived earliest)

end Discv5.IDVerify.RISCV64
