import ImportedProofs.Secp256k1PublicKey.RISCV64.Specification
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserReplay

set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access Reg memoryEvent)
open Crypto.RISCV64.Linked (Replay Images)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Secp256k1PointAffine.RISCV64 (UserPeerTrace)
open Discv5.Imported.Secp256k1PublicKey.ARM64 (compressedAt)

def Owned (scope : BorrowScope) (events : List (List Access)) : Prop :=
  ∀ group ∈ events, ∀ a ∈ nativeAccess group, CallAccess scope a

private def Before (link : Addr) (events : List (List Access)) : Prop :=
  ∀ group ∈ events, ∀ n, group.head? ≠ some (.fetch link n)

private theorem owned_append {scope : BorrowScope} {x y : List (List Access)}
    (hx : Owned scope x) (hy : Owned scope y) : Owned scope (x ++ y) := by
  intro g seen
  rcases List.mem_append.mp seen with left | right
  · exact hx g left
  · exact hy g right

private theorem before_append {link : Addr} {x y : List (List Access)}
    (hx : Before link x) (hy : Before link y) : Before link (x ++ y) := by
  intro g seen
  rcases List.mem_append.mp seen with left | right
  · exact hx g left
  · exact hy g right

private theorem child_ownership {I : Type} {family : Images I} {s t : CPU} {events}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m out : RegisterMachine} {peers asts}
    {scope : BorrowScope} (replay : Replay family s events t)
    (ran : UserPeerTrace layout ordinary m peers events asts out)
    (rights : ScopedPermissions scope s.mem) (observed : ∀ p, layout.observed p → scope.protected p) :
    Owned scope events := by
  intro group visited a member
  obtain ⟨effective, got, rfl⟩ := List.mem_map.mp member
  obtain ⟨modeled, has, actual⟩ := List.mem_flatMap.mp got
  exact ran.native_loan observed (replay.borrowed_accesses rights) group visited modeled has effective actual

variable {policy : CPU → BorrowScope}

private theorem rejected_run {base : Addr} (c : CallIn base policy) (env : Environment c)
    (invalid : ¬ validScalar (privateValue c.cpu)) :
    ∃ out, NativeSchedule c env (rejectObservation c.cpu) out ∧ NativeResult c out ∧
      (rejectObservation c.cpu).length ≤ maxSteps ∧ Owned (policy c.cpu) (rejectObservation c.cpu) := by
  let s := c.cpu
  let resources := c.body.entry.rejection
  have ready : WrapperCertified base s rejectionOps := resources.certified invalid
  obtain ⟨machine, native, view, systems, ram, _⟩ := wrapper_peer_execution (base := base) (s := s) (ops := rejectionOps) c.platform c.view ready
    (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) (env.segment 0 rejectionOps.length)
    (env.segment_length _ _)
  have r : Rejected s (executeWrapper rejectionOps s) := by
    rw [rejection_execution]
    exact (rejected_effect resources.entry.dispatch invalid c.body.returnAddress).2
  have globals := rejection_platform s
  have preserves : SamePermission s (executeWrapper rejectionOps s) :=
    fun p => (wrapper_permissions rejectionOps s p).symm
  generalize terminal : executeWrapper rejectionOps s = out at r globals preserves view
  have unaffected (p : Addr) (away : ¬ (fullStack s).Contains p) :=
    r.outside resources.entry.savedValid p (fun h => away (contains_sub c.body.entry.stack (saved_slice s)
      (by decide : 1280 + 104 ≤ 1392) p h))
  refine ⟨(out, machine),
    ⟨.reject native, ready.first_fetch (ops := rejectionOps) c.wrapperExtent c.wrapperReturn, r.pc⟩,
    ⟨⟨.invalid, invalid, r.status, ?_⟩, r.stack, r.registers, globals,
      fun p noStack _ => unaffected p noStack, ?_, ?_, view, systems, ram, preserves⟩, ?_, ready.borrowed (ops := rejectionOps) c.grants⟩
  · intro p output
    exact unaffected p (fun hs => c.body.output.stackAway p ⟨hs,output⟩)
  · intro p shared
    exact unaffected p (fun hs => c.separate p shared (.inl hs))
  · intro p key
    exact unaffected p (fun hs => c.body.entry.scalarAway p ⟨hs,key⟩)
  · rw [rejectObservation, List.length_map, wrapperTrace_length, rejection_code.2.2.2]
    exact (by decide : 145 ≤ 257).trans (Nat.le_add_left 257 _)

private theorem all_globals {base : Addr} {s : CPU} (p : SuccessSerial base s)
    (r : Reg) (hr : r = 3#5 ∨ r = 4#5) :
    (returnState p.children.affineOut).reg r = s.reg r := by
  let m := p.children.mulOut
  let a := p.children.affineOut
  have mul : m.reg r = (mulJump.step (multiplySite s)).reg r := p.children.mulResult.platform r hr
  rw [← throughMultiply_state s] at mul
  have affine : a.reg r = (enterAffine m).reg r := p.children.affineResult.globals r hr
  rw [← throughAffine_state m] at affine
  change (executeWrapper successExitOps a).reg r = s.reg r
  exact (publication_platform a r hr).trans (affine.trans
    ((affine_arguments_platform m r hr).trans (mul.trans (success_prefix_platform s r hr))))

private theorem success_result {base : Addr} (c : CallIn base policy) {out : CPU} {final : RegisterMachine}
    (returned : ReturnedSuccess c.cpu out (privateValue c.cpu))
    (globals : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r)
    (frame : ∀ addr, ¬ (fullStack c.cpu).Contains addr → ¬ (outputArea c.cpu).Contains addr →
      out.mem.cells addr = c.cpu.mem.cells addr)
    (view : VirtualState c.layout final out)
    (system : Crypto.RISCV64.SailPort.SystemRegistersAgree c.machine final)
    (metadata : RAMFrame c.ordinary c.machine final) (preserves : SamePermission c.cpu out) :
    NativeResult c (out, final) := by
  refine ⟨⟨.valid (compressedAt out.mem (c.cpu.reg 11)), returned.output, returned.status, rfl⟩,
    returned.stack, returned.preserved, globals, frame, ?_, ?_, view, system, metadata, preserves⟩
  · intro addr shared
    exact frame addr (fun hs => c.separate addr shared (.inl hs)) (fun hd => c.separate addr shared (.inr hd))
  · intro addr key
    exact frame addr (fun hs => c.body.entry.scalarAway addr ⟨hs,key⟩)
      (fun hd => c.body.output.scalarAway addr ⟨key,hd⟩)

private structure SuccessfulUserRun {base : Addr} (c : CallIn base policy) (env : Environment c)
    (p : SuccessSerial base c.cpu) (out : CPU) (final : RegisterMachine) : Prop where
  retirements : Retirements c env (successObservation p) final
  first : Before (c.cpu.reg 1) (successObservation p)
  owned : Owned (policy c.cpu) (successObservation p)
  result : ReturnedSuccess c.cpu out (privateValue c.cpu)
  globals : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  frame : ∀ addr, ¬ (fullStack c.cpu).Contains addr → ¬ (outputArea c.cpu).Contains addr →
    out.mem.cells addr = c.cpu.mem.cells addr
  view : VirtualState c.layout final out
  system : Crypto.RISCV64.SailPort.SystemRegistersAgree c.machine final
  metadata : RAMFrame c.ordinary c.machine final
  preserves : SamePermission c.cpu out

private theorem successful_user_run {base : Addr} (c : CallIn base policy) (env : Environment c)
    (p : SuccessSerial base c.cpu) :
    ∃ out final, SuccessfulUserRun c env p out final := by
  let mEvents := p.children.mulEvents
  let aEvents := latestAffine p
  let i1 := throughMultiply.length
  let i2 := i1 + mEvents.length
  let i3 := i2 + throughAffine.length
  let i4 := i3 + aEvents.length
  have native : SuccessPlatform base c.cpu :=
    ⟨c.body.multiply.codeAligned, c.body.multiply.codeExec, c.body.affine.codeAligned, c.body.affine.codeExec⟩
  obtain ⟨m0, m1, m2, m3, final, astMul, astAffine, _, ran0, ran1, ran2, ran3, ran4, _, view, result, system, frame⟩ :=
    successful_peer_execution (s := (c.cpu)) (mulOut := (p.children.mulOut)) (affineOut := (p.children.affineOut)) (mulEvents := mEvents) (affineEvents := aEvents)
      c.platform native c.view p.replay
      (env.segment 0 i1) (env.segment i1 mEvents.length) (env.segment i2 throughAffine.length)
      (env.segment i3 aEvents.length) (env.segment i4 successExitOps.length)
      (env.segment_length _ _) (env.segment_length _ _) (env.segment_length _ _)
      (env.segment_length _ _) (env.segment_length _ _)
  have p1 := wrapper_permissions throughMultiply (c.cpu)
  have p2 (addr : Addr) := (p.replay.mul.keeps_permissions addr).trans (p1 addr)
  have p3 (addr : Addr) := (wrapper_permissions throughAffine (p.children.mulOut) addr).trans (p2 addr)
  have p4 (addr : Addr) := (p.replay.affine.keeps_permissions addr).trans (p3 addr)
  have R0 : WrapperCertified base (c.cpu) throughMultiply := p.replay.beforeMultiply
  have R2 : WrapperCertified base (p.children.mulOut) throughAffine := p.replay.arguments
  have R4 : WrapperCertified base (p.children.affineOut) successExitOps := p.replay.afterAffine
  have owned : Owned (policy c.cpu) (successObservation p) := owned_append
    (owned_append
      (owned_append
        (owned_append (R0.borrowed (ops := throughMultiply) c.grants)
          (child_ownership p.replay.mul ran1 (c.grants.preserved p1) c.observed))
        (R2.borrowed (ops := throughAffine) (c.grants.preserved p2)))
      (child_ownership p.replay.affine ran3 (c.grants.preserved p3) c.observed))
    (R4.borrowed (ops := successExitOps) (c.grants.preserved p4))
  have first : Before ((c.cpu).reg 1) (successObservation p) := before_append
    (before_append
      (before_append
        (before_append (R0.first_fetch (ops := throughMultiply) c.wrapperExtent c.wrapperReturn)
          (replay_first_fetch p.replay.mul c.body.multiply.codeValid c.multiplyReturn))
        (R2.first_fetch (ops := throughAffine) c.wrapperExtent c.wrapperReturn))
      (replay_first_fetch p.replay.affine c.body.affine.codeRegionValid c.affineReturn))
    (R4.first_fetch (ops := successExitOps) c.wrapperExtent c.wrapperReturn)
  have preserves : SamePermission (c.cpu) (returnState (p.children.affineOut)) :=
    fun addr => ((wrapper_permissions successExitOps (p.children.affineOut) addr).trans (p4 addr)).symm
  have run : Retirements c env (successObservation p) final :=
    Retirements.success (mulOut := (p.children.mulOut)) (affineOut := (p.children.affineOut)) (mulEvents := mEvents) (affineEvents := aEvents)
      (m0 := m0) (m1 := m1) (m2 := m2) (m3 := m3) (final := final) (ast1 := astMul) (ast3 := astAffine)
      ran0 ran1 ran2 ran3 ran4
  refine ⟨returnState p.children.affineOut, final, ?_⟩
  exact SuccessfulUserRun.mk (out := returnState p.children.affineOut) (final := final)
    run first owned result (all_globals p) p.publication.frame view system frame preserves

private theorem success_run {base : Addr} (c : CallIn base policy) (env : Environment c)
    (p : SuccessSerial base c.cpu) :
    ∃ out, NativeSchedule c env (successObservation p) out ∧ NativeResult c out ∧
      (successObservation p).length ≤ maxSteps ∧ Owned (policy c.cpu) (successObservation p) := by
  obtain ⟨out, final, run⟩ := successful_user_run c env p
  exact ⟨(out, final), ⟨run.retirements, run.first, run.result.pc⟩,
    success_result c run.result run.globals run.frame run.view run.system run.metadata run.preserves,
    success_bound p, run.owned⟩

theorem run_in {base : Addr} (c : CallIn base policy) (env : Environment c) :
    ∃ events out, NativeSchedule c env events out ∧ NativeResult c out ∧ events.length ≤ maxSteps ∧
      Owned (policy c.cpu) events ∧ OutcomeTrace base c.cpu events := by
  by_cases valid : validScalar (privateValue c.cpu)
  · obtain ⟨p⟩ := success_serial c.body valid
    obtain ⟨out, scheduled, result, bound, owned⟩ := success_run c env p
    exact ⟨_,out,scheduled,result,bound,owned,.success valid p⟩
  · obtain ⟨out, scheduled, result, bound, owned⟩ := rejected_run c env valid
    exact ⟨_,out,scheduled,result,bound,owned,.reject valid⟩

theorem run_linux {base : Addr} (c : NativeCall base) (env : Environment c) :
    ∃ events out, NativeSchedule c env events out ∧ NativeResult c out ∧ events.length ≤ maxSteps ∧
      Owned (scopeAt base c.cpu) events ∧ OutcomeTrace base c.cpu events :=
  run_in c env

theorem same_trace {base : Addr} {other : CPU → BorrowScope}
    {s : CallIn base policy} {t : CallIn base other} {x y : List (List Access)}
    (left : OutcomeTrace base s.cpu x) (right : OutcomeTrace base t.cpu y) (same : SamePublic s t) :
    x = y := by
  cases left with
  | reject invalid =>
    cases right with
    | reject invalid' =>
      exact congrArg (List.map Prod.snd) (s.body.entry.rejection.same_trace t.body.entry.rejection
        same.control.stack same.control.key invalid invalid')
    | success valid _ => exact (invalid (same.validity.mpr valid)).elim
  | success valid l =>
    cases right with
    | reject invalid => exact (invalid (same.validity.mp valid)).elim
    | success valid' r => exact success_public s.body t.body same.control valid valid' l r

theorem native_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun ran => ran.1)
  · intro base c env
    obtain ⟨events,out,ran,result,bound,owned,_⟩ := run_linux c env
    exact ⟨out,events,ran,bound,result,owned⟩
  · intro base s t envS envT same _
    obtain ⟨es,outS,ranS,_,_,_,traceS⟩ := run_linux s envS
    obtain ⟨fs,outT,ranT,_,_,_,traceT⟩ := run_linux t envT
    have same := same_trace traceS traceT same
    exact ⟨outS,outT,es,es.length,⟨ranS,rfl⟩,⟨same.symm ▸ ranT,rfl⟩⟩

end Discv5.Imported.Secp256k1PublicKey.RISCV64

namespace RISCV64.crypto_secp256k1_public_key

theorem equal_linux : Crypto.Baseline.Stateless.Equal linuxRequirements :=
  Discv5.Imported.Secp256k1PublicKey.RISCV64.native_equal

end RISCV64.crypto_secp256k1_public_key
