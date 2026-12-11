import ImportedProofs.Discv5ReseedRISCV64.CopyObservation

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64
open Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (StatePath Retires)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

-- The most recent peer write takes precedence for its physical cell.
def applyHistory {layout : TranslatedMemory} {ordinary : Addr → Prop} :
    List (Option (PeerWrite layout ordinary)) → RegisterMachine → RegisterMachine
  | [], m => m
  | peer :: past, m => applyPeer (applyHistory past m) peer

inductive ScheduledCopyPath (layout : TranslatedMemory) (ordinary : Addr → Prop) (base : Addr) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) →
    List Discv5.Copy.RISCV64.Access → RegisterMachine → Prop where
  | nil (m) : ScheduledCopyPath layout ordinary base m [] [] m
  | cons {before next final peer peers event tail}
      (one : Retires base (applyPeer before peer) [event] next)
      (rest : ScheduledCopyPath layout ordinary base next peers tail final) :
      ScheduledCopyPath layout ordinary base before (peer :: peers) (event :: tail) final

theorem scheduleStatePath {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {base : Addr} {s t : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}
    {states : List RegisterMachine} (path : StatePath base s events states t)
    (coherent : ∀ history : List (Option (PeerWrite layout ordinary)),
      StatePath base (applyHistory history s) events
        (states.map (applyHistory history)) (applyHistory history t))
    (peers past : List (Option (PeerWrite layout ordinary))) (count : peers.length = events.length) :
    ScheduledCopyPath layout ordinary base (applyHistory past s) peers events
      (applyHistory (peers.reverse ++ past) t) := by
  induction path generalizing peers past with
  | stop =>
    cases peers with
    | nil => exact .nil _
    | cons => simp at count
  | @more s next t event tail states _ _ ih =>
    cases peers with
    | nil => simp at count
    | cons peer peers =>
      have shifted history := coherent history
      simp only [List.map_cons] at shifted
      have step := shifted (peer :: past)
      cases step with
      | more one rest =>
        have tailPath (history : List (Option (PeerWrite layout ordinary))) : StatePath base (applyHistory history next) tail
            (states.map (applyHistory history)) (applyHistory history t) := by
          cases shifted history with
          | more _ rest => exact rest
        have lengths : peers.length = tail.length := by simpa using count
        have after := ih tailPath peers (peer :: past) lengths
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact .cons one after

open Discv5.Copy.RISCV64 (Placement Entry codeRegion input output outputBacking)

structure CopyPeerAuthority {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (p : Placement) (base : Addr) (entry : RegisterMachine) (peer : PeerWrite layout ordinary) : Prop where
  ordinaryRAM : p.ordinary peer.physical
  code : ∀ a, (codeRegion base).Contains a → p.physical a ≠ peer.physical
  source : ∀ a, (input entry).Contains a → p.physical a ≠ peer.physical
  destination : ¬ outputBacking p entry peer.physical.toNat

private theorem offsetIn {r : Discv5.Baseline.Region} (fit : r.Valid)
    {i : Nat} (inSize : i < r.size) : r.Contains (r.base + BitVec.ofNat 64 i) := by
  have fits : r.base.toNat + r.size ≤ 2^64 := fit
  have index : i < 2^64 := by omega
  have sum : r.base.toNat + i < 2^64 := by omega
  unfold Discv5.Baseline.Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt index, Nat.mod_eq_of_lt sum]
  exact ⟨by omega, by omega⟩

open Discv5.Copy.RISCV64 (CodeLoaded patch_keeps_code_physical patchBoundary) in
private theorem patchCopyEntry {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {base : Addr} {m : RegisterMachine} (entry : Entry p base m)
    (peer : PeerWrite layout ordinary) (permit : CopyPeerAuthority p base m peer) :
    Entry p base (applyPeer m (some peer)) := by
  have loaded : CodeLoaded p base (applyPeer m (some peer)) := by
    apply patch_keeps_code_physical entry.loaded _ peer.byte
    intro i
    exact permit.code _ (offsetIn entry.imageFit i.isLt)
  exact { entry with loaded := loaded, ram := patchBoundary entry.ram peer.physical peer.byte permit.ordinaryRAM }

open Discv5.Copy.RISCV64 (loopPlan link pointer sourcePointer patchPlan loop_plan_patch) in
private def copyPlan (p : Placement) (base : Addr) (m : RegisterMachine) :
    List RegisterMachine × RegisterMachine :=
  loopPlan p base (link m) (output m).size m (pointer m) (sourcePointer m)

open Discv5.Copy.RISCV64 (loopPlan link pointer sourcePointer patchPlan loop_plan_patch) in
private theorem copyPlan_patch {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {base : Addr} {m : RegisterMachine} (entry : Entry p base m)
    (peer : PeerWrite layout ordinary) (permit : CopyPeerAuthority p base m peer) :
    copyPlan p base (applyPeer m (some peer)) =
      ((copyPlan p base m).1.map (fun s => applyPeer s (some peer)),
        applyPeer (copyPlan p base m).2 (some peer)) := by
  have dst (i : Nat) (bound : i < (output m).size) :
      peer.physical ≠ p.physical (pointer m + BitVec.ofNat 64 i) :=
    fun eq => permit.destination ⟨i,bound,congrArg BitVec.toNat eq⟩
  have src (i : Nat) (bound : i < (output m).size) :
      peer.physical ≠ p.physical (sourcePointer m + BitVec.ofNat 64 i) :=
    (permit.source _ (offsetIn entry.inputFit bound)).symm
  exact loop_plan_patch p base (link m) (pointer m) (sourcePointer m) peer.physical
    (output m).size m peer.byte dst src

theorem applyHistory_regs {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (history : List (Option (PeerWrite layout ordinary))) (m : RegisterMachine) :
    (applyHistory history m).regs = m.regs := by
  induction history with
  | nil => rfl
  | cons peer prior ih =>
    cases peer <;> exact ih

theorem CopyPeerAuthority.rebase {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {base : Addr} {m n : RegisterMachine} {peer : PeerWrite layout ordinary}
    (permit : CopyPeerAuthority p base m peer) (same : n.regs = m.regs) :
    CopyPeerAuthority p base n peer := by
  have args : input n = input m := by
    unfold input Discv5.Copy.RISCV64.sourcePointer Discv5.Copy.RISCV64.count
    rw [same]
  have writable : outputBacking p n peer.physical.toNat = outputBacking p m peer.physical.toNat := by
    unfold outputBacking output Discv5.Copy.RISCV64.pointer Discv5.Copy.RISCV64.count
    rw [same]
  exact ⟨permit.ordinaryRAM,permit.code,args.symm ▸ permit.source,writable.symm ▸ permit.destination⟩

theorem copyPlan_history {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {base : Addr} {m : RegisterMachine} (entry : Entry p base m)
    (permits : ∀ peer : PeerWrite layout ordinary, CopyPeerAuthority p base m peer)
    (history : List (Option (PeerWrite layout ordinary))) :
    Entry p base (applyHistory history m) ∧
      copyPlan p base (applyHistory history m) =
        ((copyPlan p base m).1.map (applyHistory history), applyHistory history (copyPlan p base m).2) := by
  induction history with
  | nil => exact ⟨entry, by simp [applyHistory]⟩
  | cons peer past ih =>
    obtain ⟨current,plan⟩ := ih
    cases peer with
    | none => exact ⟨current,plan⟩
    | some peer =>
      have grant := (permits peer).rebase (applyHistory_regs past m)
      refine ⟨patchCopyEntry current peer grant,?_⟩
      simp only [applyHistory]
      rw [copyPlan_patch current peer grant, plan]
      simp only [List.map_map, Function.comp_def]

open Discv5.Copy.RISCV64 (Call publicTrace pointer sourcePointer link count Kept loop_fetched trace_pcs) in
private theorem copyCanonical {p : Placement} {base : Addr} {m : RegisterMachine}
    (entry : Entry p base m) :
    StatePath base m (publicTrace base (output m).size (pointer m) (sourcePointer m))
      (copyPlan p base m).1 (copyPlan p base m).2 ∧
    Call base m (copyPlan p base m).2 (publicTrace base (output m).size (pointer m) (sourcePointer m)) := by
  have countReg : m.regs.get? .x12 = some (BitVec.ofNat 64 (output m).size) := by
    simpa [output] using entry.lengthRegister
  obtain ⟨path,_,returned,_⟩ := loop_fetched entry.ram (Kept.refl m) (RAMFrame.refl _ _) entry.loaded
    entry.codeAligned entry.imageFit entry.atEntry entry.outputRegister entry.sourceRegister
    entry.linkRegister entry.linkAligned (output m).size (count m).isLt countReg
      (fun _ => offsetIn entry.outputFit) (fun _ => offsetIn entry.inputFit)
  have first : ∀ e ∈ publicTrace base (output m).size (pointer m) (sourcePointer m), e.pc ≠ link m := by
    intro event seen equals
    obtain ⟨i,inside,loc⟩ := trace_pcs seen
    apply entry.returnOutside
    rw [← equals,loc]
    exact offsetIn entry.imageFit inside
  exact ⟨path,⟨path.forget,returned,first⟩⟩

open Discv5.Copy.RISCV64 (Call publicTrace pointer sourcePointer retires_first_unique) in
theorem scheduledCopy {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {p : Placement} {base : Addr} {m t : RegisterMachine} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p base m) (call : Call base m t events)
    (permits : ∀ peer : PeerWrite layout ordinary, CopyPeerAuthority p base m peer)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ScheduledCopyPath layout ordinary base m peers events (applyHistory peers.reverse t) := by
  obtain ⟨path,canonical⟩ := copyCanonical entry
  obtain ⟨endEq,traceEq⟩ := retires_first_unique canonical.retires call.retires
    canonical.returns call.returns canonical.first call.first
  have coherent (history : List (Option (PeerWrite layout ordinary))) :
      StatePath base (applyHistory history m) events
        ((copyPlan p base m).1.map (applyHistory history)) (applyHistory history t) := by
    obtain ⟨ready,plan⟩ := copyPlan_history entry permits history
    have actual := (copyCanonical ready).1
    have regs := applyHistory_regs history m
    have trace : publicTrace base (output (applyHistory history m)).size
        (pointer (applyHistory history m)) (sourcePointer (applyHistory history m)) = events := by
      unfold output pointer sourcePointer Discv5.Copy.RISCV64.count
      rw [regs]
      exact traceEq
    rw [trace, plan] at actual
    exact endEq ▸ actual
  have exactPath : StatePath base m events (copyPlan p base m).1 t := endEq ▸ traceEq ▸ path
  simpa only [applyHistory, List.append_nil] using scheduleStatePath exactPath coherent peers [] ticks

open Discv5.Copy.RISCV64 (Call publicTrace pointer sourcePointer retires_first_unique) in
theorem actualCopyTrace {p : Placement} {base : Addr} {m t : RegisterMachine}
    {events : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p base m) (call : Call base m t events) :
    events = publicTrace base (output m).size (pointer m) (sourcePointer m) := by
  obtain ⟨_,canonical⟩ := copyCanonical entry
  exact (retires_first_unique call.retires canonical.retires
    call.returns canonical.returns call.first canonical.first).2

end Discv5.Reseed.RISCV64
