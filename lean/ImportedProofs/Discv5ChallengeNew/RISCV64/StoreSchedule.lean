import ImportedProofs.Discv5ChallengeNew.RISCV64.Store

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.StoreBE.RISCV64
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite applyPeer applyHistory applyHistory_regs
  applyHistory_view projectedCPU projectedMemory)

inductive ScheduledStore (layout : TranslatedMemory) (ordinary : Addr → Prop) (base : Addr) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) →
    List Discv5.StoreBE.RISCV64.Access → RegisterMachine → Prop where
  | done (m) : ScheduledStore layout ordinary base m [] [] m
  | more {before next final peer peers e events}
      (one : Retires base (applyPeer before peer) [e] next)
      (tail : ScheduledStore layout ordinary base next peers events final) :
      ScheduledStore layout ordinary base before (peer :: peers) (e :: events) final

private theorem schedule_store_states {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {base : Addr} {m t : RegisterMachine} {events states} (path : StatePath base m events states t)
    (coherent : ∀ history : List (Option (PeerWrite layout ordinary)),
      StatePath base (applyHistory history m) events
        (states.map (applyHistory history)) (applyHistory history t))
    (peers past : List (Option (PeerWrite layout ordinary))) (count : peers.length = events.length) :
    ScheduledStore layout ordinary base (applyHistory past m) peers events
      (applyHistory (peers.reverse ++ past) t) := by
  induction path generalizing peers past with
  | stop =>
    cases peers with
    | nil => exact .done _
    | cons => simp at count
  | @more m next t e events states _ _ ih =>
    cases peers with
    | nil => simp at count
    | cons peer peers =>
      have shifted history := coherent history
      simp only [List.map_cons] at shifted
      cases shifted (peer :: past) with
      | more one _ =>
        have tailPath (history : List (Option (PeerWrite layout ordinary))) :
            StatePath base (applyHistory history next) events
              (states.map (applyHistory history)) (applyHistory history t) := by
          cases shifted history with
          | more _ tail => exact tail
        have rest := ih tailPath peers (peer :: past) (by simpa using count)
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact .more one rest

structure StorePeerAuthority {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (p : Placement) (base : Addr) (original : RegisterMachine) (peer : PeerWrite layout ordinary) : Prop where
  ram : p.ordinary peer.physical
  code : ∀ a, (codeRegion base).Contains a → p.physical a ≠ peer.physical
  output : ¬outputBacking p original peer.physical.toNat

private theorem store_patch {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {base : Addr} {m : RegisterMachine} (entry : Entry p base m)
    (peer : PeerWrite layout ordinary) (grant : StorePeerAuthority p base m peer) :
    Entry p base (applyPeer m (some peer)) := by
  refine { entry with loaded := ?_, ram := patchBoundary entry.ram peer.physical peer.byte grant.ram }
  apply patch_keeps_code_physical entry.loaded _ peer.byte
  intro i
  exact grant.code _ (region_contains_offset _ entry.imageFit _ i.isLt)

private def storePlan (p : Placement) (base : Addr) (m : RegisterMachine) :=
  callPlan p base (pointer m) (inputValue m) (link m) (output m).size m

private theorem store_patch_plan {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {base : Addr} {m : RegisterMachine} (peer : PeerWrite layout ordinary)
    (outside : ¬outputBacking p m peer.physical.toNat) :
    storePlan p base (applyPeer m (some peer)) =
      ((storePlan p base m).1.map (fun s => applyPeer s (some peer)), applyPeer (storePlan p base m).2 (some peer)) := by
  have allowed (i : Nat) (within : i < (output m).size) :
      peer.physical ≠ p.physical (pointer m + BitVec.ofNat 64 i) :=
    fun bad => outside ⟨i, within, congrArg BitVec.toNat bad⟩
  exact call_plan_patch p base (pointer m) (inputValue m) (link m)
    peer.physical (output m).size m peer.byte allowed

private theorem store_canonical {p : Placement} {base : Addr} {m : RegisterMachine} (entry : Entry p base m) :
    StatePath base m (publicTrace base (pointer m) (output m).size) (storePlan p base m).1 (storePlan p base m).2 ∧
      Call base m (storePlan p base m).2 (publicTrace base (pointer m) (output m).size) := by
  obtain ⟨path, _, returned, _⟩ := fetchedCall_tagged entry.ram entry.loaded entry.codeAligned
    entry.imageFit entry.outputFit entry.atEntry entry.outputRegister entry.valueRegister entry.lengthRegister
    entry.linkRegister entry.linkAligned entry.length
  refine ⟨path, ⟨path.forget, returned, ?_⟩⟩
  intro e seen bad
  obtain ⟨i, fit, whereAt⟩ := trace_pcs seen
  exact entry.returnOutside (bad ▸ whereAt ▸ region_contains_offset _ entry.imageFit i fit)

theorem store_scheduled {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {base : Addr} {m t : RegisterMachine} {events}
    (entry : Entry p base m) (call : Call base m t events)
    (permit : ∀ peer : PeerWrite layout ordinary, StorePeerAuthority p base m peer)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ScheduledStore layout ordinary base m peers events (applyHistory peers.reverse t) := by
  obtain ⟨path, canonical⟩ := store_canonical entry
  obtain ⟨finish, trace⟩ := retires_first_unique canonical.retires call.retires
    canonical.returns call.returns canonical.first call.first
  have stable (history : List (Option (PeerWrite layout ordinary))) :
      Entry p base (applyHistory history m) ∧
      storePlan p base (applyHistory history m) =
        ((storePlan p base m).1.map (applyHistory history), applyHistory history (storePlan p base m).2) := by
    induction history with
    | nil => simp [applyHistory, entry]
    | cons step history ih =>
      cases step with
      | none => exact ih
      | some peer =>
        obtain ⟨admitted, plan⟩ := ih
        have regs := applyHistory_regs history m
        have pinned : StorePeerAuthority p base (applyHistory history m) peer := by
          refine ⟨(permit peer).ram, (permit peer).code, ?_⟩
          unfold outputBacking output pointer count
          rw [regs]
          exact (permit peer).output
        refine ⟨store_patch admitted peer pinned, ?_⟩
        change storePlan p base (applyPeer (applyHistory history m) (some peer)) = _
        rw [store_patch_plan peer pinned.output, plan]
        simp only [List.map_map, Function.comp_def, applyHistory]
  have coherent (history : List (Option (PeerWrite layout ordinary))) :
      StatePath base (applyHistory history m) events
        ((storePlan p base m).1.map (applyHistory history)) (applyHistory history t) := by
    obtain ⟨admitted, plan⟩ := stable history
    have actual := (store_canonical admitted).1
    have traceEq : publicTrace base (pointer (applyHistory history m)) (output (applyHistory history m)).size = events := by
      unfold pointer output count
      rw [applyHistory_regs]
      exact trace
    rw [traceEq, plan] at actual
    exact finish ▸ actual
  have original : StatePath base m events (storePlan p base m).1 t := finish ▸ trace ▸ path
  simpa only [applyHistory, List.append_nil] using schedule_store_states original coherent peers [] ticks

end Discv5.ChallengeNew.RISCV64
