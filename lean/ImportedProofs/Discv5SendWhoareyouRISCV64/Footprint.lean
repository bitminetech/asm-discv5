import ImportedProofs.Discv5SendWhoareyouRISCV64.Execution

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendPacket.RISCV64 (Transcript TextLoan)
open Crypto.AES128CTR.RISCV64 (wrapperSuccessEvents)
open Discv5.Baseline (Region)

set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
attribute [local irreducible] Fragment.run Fragment.events Arm64.Memory.read64 Arm64.Memory.read8

variable {g : Program} {s t : CPU} {m n : RegisterMachine} {actual : Nat} {challenge : Challenge}

variable {plan : Schedule g} {k : RegisterMachine}

/-- Serial writes are confined to the caller's loan. A concurrent peer
    additionally has its own writable addresses outside the observed view. -/
def MayChange (plan : Schedule g) (s : CPU) (actual : Nat) (addr : Addr) : Prop :=
  writablePhysical g.layout s actual addr ∨
    (plan ≠ serial g ∧ ∃ peer : PeerWrite g.layout g.place.ordinary, peer.physical = addr)

structure Preserved (plan : Schedule g) (s : CPU) (actual : Nat) (m n : RegisterMachine) : Prop where
  effects : NativeEffects m n
  frame : RAMFrame (MayChange plan s actual) m n

theorem Preserved.trans (first : Preserved plan s actual m n) (second : Preserved plan s actual n k) :
    Preserved plan s actual m k :=
  ⟨first.effects.trans second.effects, first.frame.trans second.frame⟩

theorem peer_preserves (peer : g.Peer) (h : plan = serial g → peer = none) :
    Preserved plan s actual m (applyPeer m peer) := by
  cases peer with
  | none => exact ⟨.refl _, RAMFrame.refl _ _⟩
  | some peer =>
    refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    intro a miss
    apply Discv5.Copy.RISCV64.patchRAM_outside
    intro collision
    exact miss (.inr ⟨(fun same => by cases h same), peer, (BitVec.eq_of_toNat_eq collision).symm⟩)

theorem history_preserves (peers : List g.Peer) (h : plan = serial g → ∀ a ∈ peers, a = none) :
    Preserved plan s actual m (applyHistory peers m) := by
  induction peers with
  | nil => exact ⟨.refl _, RAMFrame.refl _ _⟩
  | cons head tail ih =>
    exact (ih (fun same a hit => h same a (List.mem_cons_of_mem _ hit))).trans
      (peer_preserves head (fun same => h same head List.mem_cons_self))

theorem native_preserves {peers : List g.Peer} {ops events} {entered : RegisterMachine}
    (entry : NativeEntry g s entered actual challenge)
    (run : ObservedPath g.layout g.place.ordinary s m peers ops n events)
    (h : plan = serial g → ∀ a ∈ peers, a = none) :
    Preserved plan s actual m n := by
  refine ⟨run.effects, ?_⟩
  induction run with
  | nil => exact RAMFrame.refl _ _
  | @cons before next final peer peers _ _ _ _ _ _ _ _ _ _ _ _ kept _ _ ih =>
    have change := peer_preserves (s := s) (actual := actual) (m := before) (plan := plan)
      peer (fun same => h same peer List.mem_cons_self)
    have frame : RAMFrame (MayChange plan s actual) (applyPeer before peer) next :=
      frame_widen kept (fun a owned => .inl (entry.owns a owned))
    exact (change.frame.trans frame).trans
      (ih (fun same a hit => h same a (List.mem_cons_of_mem _ hit)))

variable {entered : RegisterMachine}

theorem LocalSteps.preserves {f : Fragment} {trace}
    (run : LocalSteps plan s f m n trace) (entry : NativeEntry g s entered actual challenge) :
    Preserved plan s actual m n := by
  obtain ⟨_, path⟩ := run
  apply native_preserves entry path
  rintro rfl a hit
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hit
  rfl

theorem Branch.preserves {call : Callee} (run : Branch plan s call m n)
    (entry : NativeEntry g s entered actual challenge) : Preserved plan s actual m n := by
  obtain ⟨_, path⟩ := run
  apply native_preserves entry path
  rintro rfl a hit
  exact List.mem_singleton.mp hit

theorem CopyPath.preserves {seg : CopySegment} {trace}
    (run : CopyPath plan s seg m n trace) (entry : NativeEntry g s entered actual challenge) :
    Preserved plan s actual m n := by
  obtain ⟨_, place, out, pre, mapping, _, target, call, rfl⟩ := run
  have verified := RISCV64.discv5_copy.equal
  have kept := (verified.abi _ _ _ _ _ pre call).1
  have outside := (verified.memorySafety _ _ _ _ _ pre call).2.2.2.1
  have bytes : RAMFrame (MayChange plan s actual) m out := by
    intro a miss
    apply outside
    rintro ⟨i, hi, eq⟩
    let v := (Discv5.Copy.RISCV64.output m).base + BitVec.ofNat 64 i
    have hit : (Discv5.Copy.RISCV64.output m).Contains v := region_byte pre.outputFit hi
    rw [target] at hit
    have ctx := (seg.geometry entry.space.ctx entry.space.record entry.access.recordCtx).2.2.2.2 v hit
    exact miss (.inl ⟨v, .inl ctx, (mapping v).symm.trans (BitVec.eq_of_toNat_eq eq.symm)⟩)
  have first : Preserved plan s actual m out :=
    ⟨⟨kept.effects, kept.tags, kept.choice, kept.counter⟩, bytes⟩
  apply first.trans
  apply history_preserves
  rintro rfl a hit
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hit)
  rfl

theorem FrontPath.preserves {tr} (run : FrontPath plan s m n tr)
    (entry : NativeEntry g s entered actual challenge) : Preserved plan s actual m n := by
  obtain ⟨_, _, _, _, _, _, setup, jump, copy, args, branch, mask⟩ := run
  refine (setup.preserves entry).trans ((jump.preserves entry).trans ((copy.preserves entry).trans
    ((args.preserves entry).trans ((branch.preserves entry).trans (native_preserves entry mask ?_)))))
  rintro rfl a hit
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hit
  rfl

theorem MiddlePath.preserves {tr} (run : MiddlePath plan s m n tr)
    (entry : NativeEntry g s entered actual challenge) : Preserved plan s actual m n := by
  obtain ⟨_, _, _, _, _, _, setup, jump, copy, args, branch, copied, send⟩ := run
  exact (setup.preserves entry).trans ((jump.preserves entry).trans ((copy.preserves entry).trans
    ((args.preserves entry).trans ((branch.preserves entry).trans
      ((copied.preserves entry).trans (send.preserves entry))))))

end Discv5.SendWhoareyou.RISCV64
