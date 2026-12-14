import Proofs.Discv5IDVerifyRISCV64PublicInputs
import Proofs.Discv5IDVerifyRISCV64Observations

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerLocalPath nativeObservation)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)
open Discv5.Imported.Secp256k1Verify.RISCV64 (SamePublic acceptedBound)

def VerifyRetires {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {entered hashedNative final : RegisterMachine} {initial hashed returned : CPU}
    {argsPeers : List (Option (PeerWrite layout ordinary))} {callPeer : Option (PeerWrite layout ordinary)}
    {env : Nat → Option (PeerWrite layout ordinary)} {tailPeers : Nat → CPU → List (Option (PeerWrite layout ordinary))}
    (_ : VerifyStage layout ordinary linked entered hashedNative final initial hashed returned
      argsPeers callPeer env tailPeers) (groups : List (List Access)) : Prop :=
  ∃ ready child middle instructions,
    ScheduledLocal layout ordinary linked (linkedAddress linked) hashedNative argsPeers
      (Edge.verify.arguments linked) (wrapperObservations hashed (Edge.verify.arguments linked)) ready ∧
    PeerLocalPath layout ordinary ready [callPeer] [(Edge.verify.site linked).instr] child ∧
    UserPeerTrace layout ordinary child ((List.range groups.length).map env) groups instructions middle ∧
    ScheduledLocal layout ordinary linked (linkedAddress linked) middle (tailPeers groups.length returned)
      (TailBlock linked returned) (wrapperObservations returned (TailBlock linked returned)) final ∧
    groups.length ≤ acceptedBound ∧
    (∀ a ∈ edgeFetch linked .verify, a.Within layout.observed) ∧
    VerifierObserved layout groups

set_option maxRecDepth 60000 in
set_option maxHeartbeats 5000000 in
theorem VerifyStage.paired {layoutA layoutB : TranslatedMemory} {ordinaryA ordinaryB : Addr → Prop}
    {linked : LinkLayout} {enteredA hashedA finalA enteredB hashedB finalB : RegisterMachine}
    {initialA a returnedA initialB b returnedB : CPU}
    {argsA : List (Option (PeerWrite layoutA ordinaryA))} {callA : Option (PeerWrite layoutA ordinaryA)}
    {argsB : List (Option (PeerWrite layoutB ordinaryB))} {callB : Option (PeerWrite layoutB ordinaryB)}
    {envA : Nat → Option (PeerWrite layoutA ordinaryA)} {tailA : Nat → CPU → List (Option (PeerWrite layoutA ordinaryA))}
    {envB : Nat → Option (PeerWrite layoutB ordinaryB)} {tailB : Nat → CPU → List (Option (PeerWrite layoutB ordinaryB))}
    (left : VerifyStage layoutA ordinaryA linked enteredA hashedA finalA initialA a returnedA argsA callA envA tailA)
    (right : VerifyStage layoutB ordinaryB linked enteredB hashedB finalB initialB b returnedB argsB callB envB tailB)
    (same : SamePublic (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare a))
      (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare b))) :
    ∃ groups, VerifyRetires left groups ∧ VerifyRetires right groups := by
  obtain ⟨readyA, childA, middleA, oldA, insA, setupA, edgeA, bodyA, _, contextA, viewA, boundA, edgeSeenA, _, firstA, leaveA⟩ := left.run
  obtain ⟨readyB, childB, middleB, oldB, insB, setupB, edgeB, bodyB, _, contextB, viewB, boundB, edgeSeenB, _, firstB, leaveB⟩ := right.run
  obtain ⟨groups, newA, newB, instructionsA, instructionsB, replayA, replayB, returnA, returnB, bodySeenA, bodySeenB⟩ :=
    contextA.paired contextB same envA envB 0 0
  have reachedA := viewA.regs.pc.trans (congrArg some left.call.result.pc)
  have reachedB := viewB.regs.pc.trans (congrArg some right.call.result.pc)
  obtain ⟨lengthA, middleEqA⟩ := user_trace_rejoin bodyA reachedA firstA returnA
  obtain ⟨lengthB, middleEqB⟩ := user_trace_rejoin bodyB reachedB firstB returnB
  subst newA
  subst newB
  simp only [peerWindow, ← List.range_eq_range'] at replayA replayB
  exact ⟨groups,
    ⟨readyA, childA, middleA, instructionsA, setupA, edgeA, replayA, lengthA.symm ▸ leaveA, lengthA.symm ▸ boundA, edgeSeenA, bodySeenA⟩,
    ⟨readyB, childB, middleB, instructionsB, setupB, edgeB, replayB, lengthB.symm ▸ leaveB, lengthB.symm ▸ boundB, edgeSeenB, bodySeenB⟩⟩

private theorem observations_append (before : CPU) (first second : List Instruction) :
    observations before (first ++ second) =
      observations before first ++ observations (first.foldl (fun s op => op.step s) before) second := by
  induction first generalizing before with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, observations, List.foldl_cons, ih, List.append_assoc]

private theorem status_observations_then_exit (linked : LinkLayout) (s : CPU) :
    wrapperObservations s (TailBlock linked s) =
      wrapperObservations s (statusSites linked (decide (s.reg 10#5 = 0#64))) ++
      wrapperObservations (statusExit s) (exitSuffix linked) := by
  unfold TailBlock
  have projected :
      ((statusSites linked (decide (s.reg 10#5 = 0#64))) ++ exitSuffix linked).map projectSite =
      (statusOps (decide (s.reg 10#5 = 0#64)) ++ exitOps).map some := by
    simp only [List.map_append, (status_layout linked _).1, exit_ops]
  rw [local_observations projected, local_observations (status_layout linked _).1,
    local_observations (exit_ops linked), observations_append]
  by_cases accepted : s.reg 10#5 = 0#64 <;> simp [statusOps, statusExit, accepted]

theorem public_tail_observations (linked : LinkLayout) (a b : CPU)
    (pc : a.pc = b.pc) (stack : a.reg 2 = b.reg 2) (route : a.reg 10#5 = 0#64 ↔ b.reg 10#5 = 0#64) :
    wrapperObservations a (TailBlock linked a) = wrapperObservations b (TailBlock linked b) := by
  rw [status_observations_then_exit, status_observations_then_exit, status_observations linked a b pc route]
  have pcEqual : (statusExit a).pc = (statusExit b).pc := by
    rw [status_effect, status_effect]
    simp only [CPU.advance, CPU.put, pc]
  have stackEqual : (statusExit a).reg 2 = (statusExit b).reg 2 := by
    rw [status_effect, status_effect]
    simpa (config := {decide := true}) [CPU.advance, CPU.put, CPU.reg] using stack
  rw [exit_observations linked _ _ pcEqual stackEqual]

theorem VerifyRetires.reports {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {entered hashedNative final : RegisterMachine} {initial hashed returned hashChild : CPU}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    {run : VerificationTail linked env tick hashChild entered hashedNative final initial hashed returned}
    {groups : List (List Access)} (retired : VerifyRetires run groups) :
    VerifyReports run (wrapperObservations hashed (Edge.verify.arguments linked) ++ edgeFetch linked .verify ++
      groups.flatten.flatMap nativeObservation ++ wrapperObservations returned (TailBlock linked returned)) groups.length := by
  obtain ⟨ready, child, middle, instructions, args, edge, body, tail, budget, edgeSeen, bodySeen⟩ := retired
  exact ⟨ready, child, middle, groups, instructions, args, edge, body, tail, budget, rfl, rfl, edgeSeen, bodySeen⟩

end Discv5.IDVerify.RISCV64
