import ImportedProofs.Discv5ChallengeNew.ARM64.RandomCall
import ImportedProofs.Discv5ChallengeNew.ARM64.CopyCall

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Discv5.Reseed.ARM64 (observation linear saveTrace allocateTrace headerTrace loadsTrace exitTrace)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

def AccessSites (inCode : Word → Prop) (events : List InstructionObservation) : Prop :=
  ∀ e ∈ events, inCode e.pc

theorem AccessSites.append {inCode : Word → Prop} {a b : List InstructionObservation}
    (first : AccessSites inCode a) (second : AccessSites inCode b) : AccessSites inCode (a ++ b) := by
  intro e seen
  rcases List.mem_append.mp seen with early | late
  · exact first e early
  · exact second e late

theorem AccessSites.subset {small large : Word → Prop} {events : List InstructionObservation}
    (sites : AccessSites small events) (incl : ∀ p, small p → large p) : AccessSites large events :=
  fun e seen => incl e.pc (sites e seen)

private theorem sites_at_offsets {base : Word} {n : Nat} {events : List InstructionObservation}
    {offsets : List Nat} (valid : (⟨base,n⟩ : Region).Valid)
    (bound : offsets.all (· < n) = true)
    (offsets_eq : events.map InstructionObservation.pc = offsets.map (site base)) :
    AccessSites (⟨base,n⟩ : Region).Contains events := by
  intro e seen
  have listed := List.mem_map_of_mem (f := InstructionObservation.pc) seen
  rw [offsets_eq] at listed
  obtain ⟨offset, member, addr⟩ := List.mem_map.mp listed
  rw [← addr]
  exact caller_region_contains_offset _ valid _ (of_decide_eq_true (List.all_eq_true.mp bound _ member))

open Random.ARM64 in
private theorem random_enter_sites {base sp : Word} (valid : (wrapperImage base).Valid) :
    AccessSites (wrapperImage base).Contains (entryObservations base sp) :=
  sites_at_offsets (offsets := [0,4,8,12,16,20,24,28,32,36,40]) valid (by decide) (by
    simp [entryObservations, saveTrace, allocateTrace, linear, observation, site, BitVec.add_assoc])

open Random.ARM64 in
private theorem random_leave_sites {base sp ret : Word} (valid : (wrapperImage base).Valid) :
    AccessSites (wrapperImage base).Contains (exitTrace (base+152#64) sp ret) :=
  sites_at_offsets (offsets := [152,156,160,164,168,172,176,180]) valid (by decide) (by
    simp [exitTrace, loadsTrace, linear, observation, site, BitVec.add_assoc])

open Random.ARM64 in
private theorem random_prepare_sites {base sp root : Word} (valid : (wrapperImage base).Valid) :
    AccessSites (wrapperImage base).Contains (prepareObservations (base+48#64) sp root) :=
  sites_at_offsets (offsets := [48,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108]) valid (by decide) (by
    simp [prepareObservations, headerTrace, linear, observation, site, BitVec.add_assoc])

open Random.ARM64 in
private theorem random_copy_args_sites {base sp : Word} (valid : (wrapperImage base).Valid) :
    AccessSites (wrapperImage base).Contains (copyArgObservations base sp) :=
  sites_at_offsets (offsets := [116,120,124,128,132,136]) valid (by decide) (by
    simp [copyArgObservations, linear, observation, site])

open Random.ARM64 in
private theorem random_resume_sites {base sp : Word} (valid : (wrapperImage base).Valid) :
    AccessSites (wrapperImage base).Contains (resumeObservations base sp) :=
  sites_at_offsets (offsets := [144,148]) valid (by decide) (by
    simp [resumeObservations, linear, observation, site])

open Random.ARM64 in
private theorem random_single_site {base sp nextPC : Word} {offset : Nat}
    (valid : (wrapperImage base).Valid) (fit : offset < 184) :
    AccessSites (wrapperImage base).Contains [observation (site base offset) nextPC sp sp] :=
  sites_at_offsets (offsets := [offset]) valid (by simpa using fit) rfl

open Random.ARM64 in
private theorem copy_observation_sites {sp ret : Word} {trace : List Copy.ARM64.Observation}
    {inCode : Word → Prop} (known : ∀ e ∈ trace, inCode e.pc) :
    AccessSites inCode (copyObservations sp ret trace) := by
  induction trace with
  | nil => simp [AccessSites, copyObservations]
  | cons e rest ih =>
    intro event seen
    simp only [copyObservations, List.mem_cons] at seen
    rcases seen with rfl | later
    · exact known _ List.mem_cons_self
    · exact ih (fun b member => known b (List.mem_cons_of_mem _ member)) event later

open Random.ARM64 in
private theorem random_loop_sites {base sha copy : Word} {calls : BranchWords} {fpcr}
    {v t : State} {events : List InstructionObservation} {inCode : Word → Prop}
    (loop : ObservedLoop base sha copy calls fpcr v events t) (valid : (wrapperImage base).Valid)
    (wrapper : ∀ p, (wrapperImage base).Contains p → inCode p)
    (digest : ∀ p, (callerImage sha).Contains p → inCode p)
    (copyCode : ∀ p, (copyImage copy).Contains p → inCode p) : AccessSites inCode events := by
  induction loop with
  | zero =>
    exact (random_single_site (offset := 44) valid (by decide)).subset wrapper
  | @more v next t digestTrace copyTrace rest _ first _ ih =>
    obtain ⟨digestOut, copyOut, shaRun, copyEntry, copyRun, _⟩ := first.child
    obtain ⟨audit, audited⟩ := shaRun.auditedTrace
    have shaSites : AccessSites inCode digestTrace := by
      intro e seen
      apply digest
      simpa using audited.safe.fetches e seen 0 (by decide)
    have copySites : AccessSites inCode (copyObservations v.sp (base+144#64) copyTrace) := by
      apply copy_observation_sites
      intro e seen
      apply copyCode
      have granted := (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ copyEntry copyRun).1 e seen
      have within := (granted.2.1 0 (by decide)).1
      have codeValid : (copyImage copy).Valid := copyEntry.codeValid
      exact within_region codeValid (by simpa [copyInput, Discv5.Reseed.ARM64.linkState] using within)
    apply AccessSites.append _ ih
    unfold iterationObservations
    apply AccessSites.append ((random_single_site (offset := 44) valid (by decide)).subset wrapper)
    apply AccessSites.append ((random_prepare_sites valid).subset wrapper)
    apply AccessSites.append ((random_single_site (offset := 112) valid (by decide)).subset wrapper)
    apply AccessSites.append shaSites
    apply AccessSites.append ((random_copy_args_sites valid).subset wrapper)
    apply AccessSites.append ((random_single_site (offset := 140) valid (by decide)).subset wrapper)
    exact copySites.append ((random_resume_sites valid).subset wrapper)

theorem random_call_sites {s v t : State} {sha calls off ret} (entry : Entry s sha calls)
    (call : RandomCall s v off ret) (fits : off + 16 ≤ 135) {events : List InstructionObservation}
    (actual : Random.ARM64.Completed (randomBase s.pc) sha (copyBase s.pc) calls v t events) :
    AccessSites (InRegions (codeRegions s sha)) events := by
  have ready := random_entry entry call fits
  have certified := actual.result ready
  obtain ⟨mid, loopEvents, run, _, rfl⟩ := certified.observations
  have wrapperFor : ∀ p, (Random.ARM64.wrapperImage (randomBase s.pc)).Contains p →
      InRegions (codeRegions s sha) p :=
    fun p h => ⟨_, by simp [codeRegions, Random.ARM64.wrapperImage], h⟩
  have shaFor : ∀ p, (callerImage sha).Contains p → InRegions (codeRegions s sha) p :=
    fun p h => ⟨_, by simp [codeRegions], h⟩
  have copyFor : ∀ p, (Random.ARM64.copyImage (copyBase s.pc)).Contains p →
      InRegions (codeRegions s sha) p :=
    fun p h => ⟨_, by simp [codeRegions, Random.ARM64.copyImage], h⟩
  exact ((random_enter_sites ready.ownValid).subset wrapperFor).append
    ((random_loop_sites run ready.ownValid wrapperFor shaFor copyFor).append
      ((random_leave_sites ready.ownValid).subset wrapperFor))

end Discv5.ChallengeNew.ARM64
