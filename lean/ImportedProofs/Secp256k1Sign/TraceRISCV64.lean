import ImportedProofs.Secp256k1Sign.ResourcesRISCV64

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
  (TranslatedMemory PeerWrite PeerLocalPath ScheduledCopyPath nativeCopyObservation nativeObservation fetchGranules)
open Discv5.IDVerify.RISCV64 (hashLayout hashCallView scopedHashSchedule peerWindow
  observation_within long_instruction_scalar observation_disjoint)
open Discv5.Reseed.RISCV64 (grantFetches grantData)
theorem ScheduledLocal.within {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkLayout} {base : Addr} {m final : RegisterMachine} {peers code trace}
    (path : ScheduledLocal layout ordinary linked base m peers code trace final) :
    ∀ a ∈ trace, a.Within layout.observed := by
  induction path with
  | nil => simp
  | @cons before next final peer peers site tail remaining s op _ atSite fetch permissions _ _ _ _ ih =>
    have long := long_instruction_scalar atSite.bits
    intro a member
    rcases List.mem_append.mp member with head | later
    · rcases List.mem_append.mp head with instruction | data
      · exact observation_within (grantFetches fetch atSite.executable atSite.even long _ instruction)
      · exact observation_within (grantData atSite.valid permissions atSite.data _ data)
    · exact ih _ later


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

end Discv5.IDSign.RISCV64
