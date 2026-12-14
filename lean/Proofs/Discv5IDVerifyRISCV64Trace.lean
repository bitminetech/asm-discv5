import Proofs.Discv5IDVerifyRISCV64Complete

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
  (TranslatedMemory PeerWrite PeerLocalPath ScheduledCopyPath nativeCopyObservation nativeObservation fetchGranules)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)
open Discv5.Copy.RISCV64 (Call publicTrace)
open Discv5.Hash.RISCV64 (HashNativeRun message_size prefixBlock digestArgsBlock restoreBlock)

def edgeFetch (linked : LinkLayout) (edge : Edge) : List Access :=
  edge.fetches linked (linkedAddress linked)

def CopyReports {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {linked : LinkLayout} {initial : CPU} {copy : CopyEdge} {peers : CopyPeers layout ordinary linked copy}
    {m final : RegisterMachine} {s t : CPU}
    (_ : CopyStage layout ordinary entered initial linked copy peers m final s t) (trace : List Access) : Prop :=
  ∃ ready child serial events,
    let base := linkedAddress linked
    ScheduledLocal layout ordinary linked base m peers.arguments (copy.edge.arguments linked)
      (wrapperObservations s (copy.edge.arguments linked)) ready ∧
    PeerLocalPath layout ordinary ready [peers.branch] [(copy.edge.site linked).instr] child ∧
    Call (copy.address linked base) child serial events ∧
    ScheduledCopyPath layout ordinary (copy.address linked base) child peers.body events final ∧
    events = publicTrace (copy.address linked base) copy.size
      (copy.edge.argumentValues s).1 (copy.edge.argumentValues s).2.1 ∧
    trace = wrapperObservations s (copy.edge.arguments linked) ++ edgeFetch linked copy.edge ++
      events.flatMap nativeCopyObservation ∧
    (∀ a ∈ edgeFetch linked copy.edge ++ events.flatMap nativeCopyObservation, a.Within layout.observed)

theorem CopyStage.reports {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {linked : LinkLayout} {initial : CPU} {copy : CopyEdge} {peers : CopyPeers layout ordinary linked copy}
    {m final : RegisterMachine} {s t : CPU}
    (run : CopyStage layout ordinary entered initial linked copy peers m final s t) :
    ∃ trace, CopyReports run trace := by
  obtain ⟨ready, child, serial, events, args, branch, call, body, exactEvents, seen⟩ := run.native
  exact ⟨_, ready, child, serial, events, args, branch, call, body, exactEvents, rfl, seen⟩

theorem CopyReports.within {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {linked : LinkLayout} {initial : CPU} {copy : CopyEdge} {peers : CopyPeers layout ordinary linked copy}
    {m final : RegisterMachine} {s t : CPU}
    {run : CopyStage layout ordinary entered initial linked copy peers m final s t} {trace : List Access}
    (report : CopyReports run trace) : ∀ a ∈ trace, a.Within layout.observed := by
  obtain ⟨_, _, _, _, args, _, _, _, _, rfl, owned⟩ := report
  intro a seen
  rw [List.append_assoc] at seen
  exact (List.mem_append.mp seen).elim (args.within a) (owned a)

inductive CopyPrefixReports {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {linked : LinkLayout} {initial : CPU} {peers : ∀ copy, CopyPeers layout ordinary linked copy}
    {prefixPeers : List (Option (PeerWrite layout ordinary))} :
    {edge : CopyEdge} → {final : RegisterMachine} → {s : CPU} →
      CopyPrefix layout ordinary entered initial linked peers prefixPeers edge final s → List Access → Prop where
  | entry {m} {run : ScheduledLocal layout ordinary linked (linkedAddress linked) entered prefixPeers
      (entryPrefix linked) (wrapperObservations initial (entryPrefix linked)) m} :
    CopyPrefixReports (.start run) (wrapperObservations initial (entryPrefix linked))
  | domain {m n s} {a b : List Access}
      {prefixRun : CopyPrefix layout ordinary entered initial linked peers prefixPeers .domain m (entryState initial)}
      {copy : CopyStage layout ordinary entered initial linked .domain (peers .domain) m n (entryState initial) s} :
      CopyPrefixReports prefixRun a → CopyReports copy b → CopyPrefixReports (.challenge prefixRun copy) (a ++ b)
  | challenge {m n s t} {a b : List Access}
      {prefixRun : CopyPrefix layout ordinary entered initial linked peers prefixPeers .challenge m s}
      {copy : CopyStage layout ordinary entered initial linked .challenge (peers .challenge) m n s t} :
      CopyPrefixReports prefixRun a → CopyReports copy b → CopyPrefixReports (.ephemeral prefixRun copy) (a ++ b)
  | ephemeral {m n s t} {a b : List Access}
      {prefixRun : CopyPrefix layout ordinary entered initial linked peers prefixPeers .ephemeral m s}
      {copy : CopyStage layout ordinary entered initial linked .ephemeral (peers .ephemeral) m n s t} :
      CopyPrefixReports prefixRun a → CopyReports copy b → CopyPrefixReports (.destination prefixRun copy) (a ++ b)

theorem CopyPrefix.reports {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {linked : LinkLayout} {initial : CPU} {peers : ∀ copy, CopyPeers layout ordinary linked copy}
    {prefixPeers : List (Option (PeerWrite layout ordinary))} {edge : CopyEdge}
    {final : RegisterMachine} {s : CPU}
    (run : CopyPrefix layout ordinary entered initial linked peers prefixPeers edge final s) :
    ∃ trace, CopyPrefixReports run trace := by
  induction run with
  | start localRun => exact ⟨wrapperObservations initial (entryPrefix linked), .entry (run := localRun)⟩
  | challenge _ copy ih =>
    obtain ⟨_, prefixTrace⟩ := ih
    obtain ⟨_, childTrace⟩ := copy.reports
    exact ⟨_, .domain prefixTrace childTrace⟩
  | ephemeral _ copy ih =>
    obtain ⟨_, prefixTrace⟩ := ih
    obtain ⟨_, childTrace⟩ := copy.reports
    exact ⟨_, .challenge prefixTrace childTrace⟩
  | destination _ copy ih =>
    obtain ⟨_, prefixTrace⟩ := ih
    obtain ⟨_, childTrace⟩ := copy.reports
    exact ⟨_, .ephemeral prefixTrace childTrace⟩

theorem CopyPrefixReports.within {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {linked : LinkLayout} {initial : CPU} {peers : ∀ copy, CopyPeers layout ordinary linked copy}
    {prefixPeers : List (Option (PeerWrite layout ordinary))} {edge : CopyEdge} {final : RegisterMachine} {s : CPU}
    {run : CopyPrefix layout ordinary entered initial linked peers prefixPeers edge final s} {trace : List Access}
    (report : CopyPrefixReports run trace) : ∀ a ∈ trace, a.Within layout.observed := by
  induction report with
  | @entry _ localRun => exact localRun.within
  | domain _ child ih | challenge _ child ih | ephemeral _ child ih =>
    intro a seen
    exact (List.mem_append.mp seen).elim (ih a) (child.within a)

def HashReports {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {entered beforeNative hashedNative : RegisterMachine} {initial before hashed : CPU}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    (_ : let child := hashEntry linked (Edge.digest.prepare before)
      HashStage layout ordinary linked entered beforeNative hashedNative initial before hashed
        (peerWindow env (digestArgumentsTick linked tick) (Edge.digest.arguments linked).length)
        (env (digestArgumentsTick linked tick + (Edge.digest.arguments linked).length))
        (scopedHashSchedule (hashImage linked) child env (hashBodyTick linked tick)))
    (trace : List Access) : Prop :=
  let child := hashEntry linked (Edge.digest.prepare before)
  ∃ ready entry events,
    ScheduledLocal layout ordinary linked (linkedAddress linked) beforeNative
      (peerWindow env (digestArgumentsTick linked tick) (Edge.digest.arguments linked).length)
      (Edge.digest.arguments linked) (wrapperObservations before (Edge.digest.arguments linked)) ready ∧
    PeerLocalPath layout ordinary ready [env (digestArgumentsTick linked tick + (Edge.digest.arguments linked).length)]
      [(Edge.digest.site linked).instr] entry ∧
    HashNativeRun (hashLayout layout child) ordinary (hashImage linked) (hashCallView layout child child)
      (scopedHashSchedule (hashImage linked) child env (hashBodyTick linked tick)) entry events hashedNative ∧
    trace = wrapperObservations before (Edge.digest.arguments linked) ++ edgeFetch linked .digest ++ events ∧
    (∀ a ∈ edgeFetch linked .digest ++ events, a.Within layout.observed)

theorem HashReports.within {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {entered beforeNative hashedNative : RegisterMachine} {initial before hashed : CPU}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    {run : let child := hashEntry linked (Edge.digest.prepare before)
      HashStage layout ordinary linked entered beforeNative hashedNative initial before hashed
        (peerWindow env (digestArgumentsTick linked tick) (Edge.digest.arguments linked).length)
        (env (digestArgumentsTick linked tick + (Edge.digest.arguments linked).length))
        (scopedHashSchedule (hashImage linked) child env (hashBodyTick linked tick))}
    {trace : List Access} (report : HashReports (env := env) (tick := tick) run trace) :
    ∀ a ∈ trace, a.Within layout.observed := by
  obtain ⟨_, _, _, args, _, _, rfl, owned⟩ := report
  intro a seen
  rw [List.append_assoc] at seen
  exact (List.mem_append.mp seen).elim (args.within a) (owned a)

def VerifyReports {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {entered hashedNative final : RegisterMachine} {initial hashed returned hashChild : CPU}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    (_ : VerificationTail linked env tick hashChild entered hashedNative final initial hashed returned)
    (trace : List Access) (steps : Nat) : Prop :=
  let argsTick := verifyArgumentsTick linked hashChild tick
  let argsCount := (Edge.verify.arguments linked).length
  let callTick := verifyBodyTick linked hashChild tick
  ∃ ready child middle events instructions,
    ScheduledLocal layout ordinary linked (linkedAddress linked) hashedNative (peerWindow env argsTick argsCount)
      (Edge.verify.arguments linked) (wrapperObservations hashed (Edge.verify.arguments linked)) ready ∧
    PeerLocalPath layout ordinary ready [env (argsTick + argsCount)] [(Edge.verify.site linked).instr] child ∧
    UserPeerTrace layout ordinary child ((List.range events.length).map (fun i => env (callTick + i)))
      events instructions middle ∧
    ScheduledLocal layout ordinary linked (linkedAddress linked) middle (tailPeersAt linked env callTick events.length returned)
      (TailBlock linked returned) (wrapperObservations returned (TailBlock linked returned)) final ∧
    events.length ≤ Discv5.Imported.Secp256k1Verify.RISCV64.acceptedBound ∧
    steps = events.length ∧
    trace = wrapperObservations hashed (Edge.verify.arguments linked) ++ edgeFetch linked .verify ++
      (events.flatten.flatMap nativeObservation) ++ wrapperObservations returned (TailBlock linked returned) ∧
    (∀ a ∈ edgeFetch linked .verify, a.Within layout.observed) ∧
    VerifierObserved layout events

structure ReportedInvocation {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat} {entered final : RegisterMachine}
    {initial logical : CPU} (run : ObservedInvocation layout ordinary linked env tick entered final initial logical)
    (trace : List Access) (steps : Nat) : Prop where
  traceStages : ∃ ephemeralEnd beforeNative hashedNative domain challenge ephemeral before hashed returned,
    let child := hashEntry linked (Edge.digest.prepare before)
    let digestTick := digestArgumentsTick linked tick
    let digestArgs := (Edge.digest.arguments linked).length
    ∃ previous : CopyPrefix layout ordinary entered initial linked (fun copy => copy.peersAt linked env tick)
      (peerWindow env tick (entryPrefix linked).length) .destination ephemeralEnd ephemeral,
    ∃ fourth : CopyStage layout ordinary entered initial linked .destination
      (CopyEdge.destination.peersAt linked env tick) ephemeralEnd beforeNative ephemeral before,
    ∃ hash : HashStage layout ordinary linked entered beforeNative hashedNative initial before hashed
      (peerWindow env digestTick digestArgs) (env (digestTick + digestArgs))
      (scopedHashSchedule (hashImage linked) child env (hashBodyTick linked tick)),
    ∃ verify : VerificationTail linked env tick child entered hashedNative final initial hashed returned,
    ∃ first last digest body count,
      CopiedPreimage initial domain challenge ephemeral before layout.observed ∧
      CopyPrefixReports previous first ∧ CopyReports fourth last ∧ HashReports hash digest ∧ VerifyReports verify body count ∧
      logical = exitState (statusExit returned) ∧
      trace = first ++ last ++ digest ++ body ∧ steps = verifyBodyTick linked child tick - tick + count +
        (TailBlock linked returned).length

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
theorem ObservedInvocation.reports {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat} {entered final : RegisterMachine}
    {initial logical : CPU} (run : ObservedInvocation layout ordinary linked env tick entered final initial logical) :
    ∃ trace steps, ReportedInvocation run trace steps := by
  obtain ⟨ephemeralEnd, beforeNative, hashedNative, domain, challenge, ephemeral, before, hashed, returned,
    previous, fourth, copied, hash, verify, finalLogical⟩ := run.run
  obtain ⟨first, firstTrace⟩ := previous.reports
  obtain ⟨last, lastTrace⟩ := fourth.reports
  obtain ⟨digestReady, digestEntry, digestEvents, digestArgs, digestBranch, digestRun, digestWithin⟩ := hash.run
  obtain ⟨ready, child, middle, events, instructions, args, branch, body, _, _, _, bound, branchWithin, bodyWithin, _, tail⟩ := verify.run
  let digestSeen := wrapperObservations before (Edge.digest.arguments linked) ++ edgeFetch linked .digest ++ digestEvents
  let bodySeen := wrapperObservations hashed (Edge.verify.arguments linked) ++ edgeFetch linked .verify ++
    events.flatten.flatMap nativeObservation ++ wrapperObservations returned (TailBlock linked returned)
  let steps := verifyBodyTick linked (hashEntry linked (Edge.digest.prepare before)) tick - tick +
    events.length + (TailBlock linked returned).length
  refine ⟨first ++ last ++ digestSeen ++ bodySeen, steps, ⟨⟨ephemeralEnd, beforeNative, hashedNative, domain, challenge, ephemeral, before, hashed,
    returned, previous, fourth, hash, verify, first, last, digestSeen, bodySeen, events.length,
    copied, firstTrace, lastTrace, ?_, ?_, finalLogical, rfl, rfl⟩⟩⟩
  · exact ⟨digestReady, digestEntry, digestEvents, digestArgs, digestBranch, digestRun, rfl, digestWithin⟩
  · exact ⟨ready, child, middle, events, instructions, args, branch, body, tail, bound, rfl, rfl, branchWithin, bodyWithin⟩

theorem VerifyReports.within {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {entered hashedNative final : RegisterMachine} {initial hashed returned hashChild : CPU}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    {run : VerificationTail linked env tick hashChild entered hashedNative final initial hashed returned}
    {trace : List Access} {steps : Nat} (report : VerifyReports run trace steps) :
    ∀ a ∈ trace, a.Within layout.observed := by
  obtain ⟨_, _, _, _, _, args, _, _, tail, _, _, rfl, edge, body⟩ := report
  intro a seen
  simp only [List.mem_append] at seen
  rcases seen with ((setup | branch) | child) | finish
  · exact args.within a setup
  · exact edge a branch
  · exact body a child
  · exact tail.within a finish

theorem ReportedInvocation.within {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat} {entered final : RegisterMachine}
    {initial logical : CPU} {run : ObservedInvocation layout ordinary linked env tick entered final initial logical}
    {trace : List Access} {steps : Nat} (report : ReportedInvocation run trace steps) :
    ∀ a ∈ trace, a.Within layout.observed := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, left, right, digest, verify, _, rfl, _⟩ :=
    report.traceStages
  intro a seen
  simp only [List.mem_append] at seen
  rcases seen with ((setup | copy) | hash) | child
  · exact left.within a setup
  · exact right.within a copy
  · exact digest.within a hash
  · exact verify.within a child

theorem ReportedInvocation.race_free {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat} {entered final : RegisterMachine}
    {initial logical : CPU} {run : ObservedInvocation layout ordinary linked env tick entered final initial logical}
    {trace : List Access} {steps : Nat} (report : ReportedInvocation run trace steps)
    (peer : PeerWrite layout ordinary) :
    ∀ a ∈ trace, a.Within (fun address => layout.backing address ≠ peer.physical) :=
  fun a seen => observation_disjoint (report.within a seen) peer

def invocationBound : Nat :=
  67 + (7 * 155 + 8) + (7 * 155 + 2 + 64 + callSteps 155) +
    Discv5.Imported.Secp256k1Verify.RISCV64.acceptedBound

theorem wrapper_prefix_budget (linked : LinkLayout) (child : CPU) (tick : Nat)
    (count : child.reg 11 = 155) :
    verifyBodyTick linked child tick - tick ≤ 49 + (7 * 155 + 8) + (7 * 155 + 2 + 64 + callSteps 155) := by
  unfold verifyBodyTick verifyArgumentsTick hashBodyTick digestArgumentsTick hashSHASteps hashSetupSteps
  have countNat : (child.reg 11).toNat = 155 := by rw [count]; decide
  rw [message_size, countNat]
  simp only [CopyEdge.scheduleOffset, CopyEdge.steps]
  have h : (entryPrefix linked).length + ((CopyEdge.domain).edge.arguments linked).length +
      ((CopyEdge.challenge).edge.arguments linked).length + ((CopyEdge.ephemeral).edge.arguments linked).length +
      ((CopyEdge.destination).edge.arguments linked).length + (Edge.digest.arguments linked).length +
      (Edge.verify.arguments linked).length + 6 ≤ 49 := by cases linked <;> decide
  have hash : (prefixBlock (hashImage linked)).length + (digestArgsBlock (hashImage linked)).length +
      (restoreBlock (hashImage linked)).length + 5 ≤ 64 := by cases linked <;> decide
  simp only [CopyEdge.size]
  omega

theorem tail_budget (linked : LinkLayout) (returned : CPU) : (TailBlock linked returned).length ≤ 18 := by
  unfold TailBlock
  cases decide (returned.reg 10 = 0) <;> cases linked <;> decide

theorem ReportedInvocation.budget {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat} {entered final : RegisterMachine}
    {initial logical : CPU} {run : ObservedInvocation layout ordinary linked env tick entered final initial logical}
    {trace : List Access} {steps : Nat} (reported : ReportedInvocation run trace steps) :
    steps ≤ invocationBound := by
  obtain ⟨_, _, _, _, _, _, before, _, returned, _, _, _, _, _, _, _, _, count,
    copied, _, _, _, verify, _, _, stepCount⟩ := reported.traceStages
  obtain ⟨_, _, _, events, _, _, _, _, _, bound, equalCount, _⟩ := verify
  have argCount : (hashEntry linked (Edge.digest.prepare before)).reg 11 = 155 :=
    (hash_arguments_from_copies copied.sequence linked).2.1
  have prefixBound := wrapper_prefix_budget linked _ tick argCount
  have tail := tail_budget linked returned
  unfold invocationBound
  omega

end Discv5.IDVerify.RISCV64
