import Proofs.Discv5PrefixEqualARM64Call
import Proofs.Discv5IPFitsARM64Step
import Requirements.Discv5PrefixEqualARM64

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt)
open Discv5.Bucket.ARM64 (offset_in)

set_option maxRecDepth 4096

def CallSite.resume (site : CallSite) : Site :=
  match site with
  | .candidateLAN => 20
  | .subnetPrefix => 42
  | .slotLAN => 47

def enterCall (initial s : State) (site : CallSite) : State :=
  writeAt s 30 (sitePC initial.pc site.resume) (site.target initial.pc)

theorem retire_call {initial s : State} (entry : Entry initial)
    (site : CallSite) (cursor : Cursor initial site.site s) :
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc site.site, none, none⟩]
      (enterCall initial s site) := by
  apply cursor.instruction entry
  · rw [call_opcode]
    change writeAt s 30 (s.pc + 4#64) (s.pc + site.delta) = enterCall initial s site
    rw [cursor.pc, call_target]
    have next : sitePC initial.pc site.site + 4#64 = sitePC initial.pc site.resume :=
      site_add _ _ _ _ (by cases site <;> rfl)
    rw [next]
    rfl
  · rw [call_opcode]
    exact congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc

namespace PrefixCall
open Discv5.Model.PrefixEqual.ARM64 (Observation Preserves)

def event (e : Observation) : Access := ⟨e.1, e.2.map (fun a => (a, 1)), none⟩

private theorem compatible (base child : Address) (s : State) (i : Fin 20) :
    let op := Discv5.Model.PrefixEqual.ARM64.instructions[i.val]!
    (program base).evalInst op s = (Discv5.Model.PrefixEqual.ARM64.program child).evalInst op s ∧
    observe s op = event (Discv5.Model.PrefixEqual.ARM64.observe op s) := by
  have sites : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨
      i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨
      i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 ∨ i.val = 19 := by omega
  rcases sites with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq |
    eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals rw [eq]; exact ⟨rfl, rfl⟩

theorem inline_prefix {initial s t : State} {trace : List Observation}
    (entry : Entry initial) (span : (prefixCode initial).Valid)
    (run : Discv5.Model.PrefixEqual.ARM64.Replay (prefixTarget initial.pc) s trace t) :
    Replay initial.pc (returnPC initial) s (trace.map event) t := by
  induction run with
  | done => exact .done _
  | @next before after tail i atPC live fetched _ ih =>
    have bound : 4 * i.val < (prefixCode initial).size := by
      change 4 * i.val < 80
      have := i.isLt
      omega
    have inside : (prefixCode initial).Contains before.pc := by
      rw [atPC]
      exact offset_in span bound
    have agrees := compatible initial.pc (prefixTarget initial.pc) before i
    simp only [List.map_cons, ← agrees.2]
    exact .next live (fun eq => entry.returnOutside _ (by simp) (eq ▸ inside)) fetched (prefix_member i) (agrees.1.symm ▸ ih)

private theorem prefix_frame {s t : State} (kept : Preserves s t) : CoreFrame s t := by
  have ambientEq := congrArg ARM64.ambient kept.ambientEq
  refine ⟨ambientEq, ?_⟩
  intro i preserved
  have allowed (r : BitVec 5) (h : clobbered r = true) : i ≠ r := by
    intro same
    subst i
    rw [h] at preserved
    contradiction
  by_cases zero : i = 31#5
  · subst i
    rfl
  · simpa only [State.readReg64, show (i == 31#5) = false from beq_eq_false_iff_ne.mpr zero,
      Bool.false_eq_true, if_false] using kept.registers i
      (allowed 0 rfl) (allowed 1 rfl) (allowed 2 rfl) (allowed 3 rfl)
      (allowed 4 rfl) (allowed 5 rfl) (allowed 6 rfl)

def publicEvents (base left right : Address) (bits : Nat) : List Access :=
  (Discv5.Model.PrefixEqual.ARM64.callTrace base left right bits).map event

private theorem public_events_of_call (callee : Discv5.Requirements.PrefixEqual.ARM64.Expected)
    {s final : State} {trace : List Observation}
    (entry : Discv5.Requirements.PrefixEqual.ARM64.Entry s)
    (finished : Discv5.Requirements.PrefixEqual.ARM64.Completed s final trace) :
    trace.map event = publicEvents s.pc (Discv5.Requirements.PrefixEqual.ARM64.left s)
      (Discv5.Requirements.PrefixEqual.ARM64.right s) (Discv5.Requirements.PrefixEqual.ARM64.bits s) := by
  obtain ⟨other, run, _, returned, _⟩ := Discv5.Model.PrefixEqual.ARM64.replay s entry.loaded entry.running
    entry.leftReadable entry.rightReadable
  have outcome : Discv5.Requirements.PrefixEqual.ARM64.Completed s other _ := ⟨run, returned⟩
  have same : Discv5.Requirements.PrefixEqual.ARM64.PublicEq s s := ⟨rfl, rfl, rfl, rfl, rfl⟩
  exact congrArg (List.map event) (callee.publicTrace s s final other _ _ entry entry same finished outcome)

def ChildSafety (initial s : State) (trace : List Access) : Prop :=
  let entered := enterCall initial s .subnetPrefix
  ∃ childTrace : List Observation,
    trace = [⟨sitePC initial.pc 41, none, none⟩] ++ childTrace.map event ∧
      (∀ observation ∈ childTrace, entered.mem.canExec observation.1 4 = true ∧
        ∀ i < 4, (Discv5.Requirements.PrefixEqual.ARM64.codeExtent entered).Contains
          (observation.1 + BitVec.ofNat 64 i)) ∧
      (∀ a ∈ childTrace.filterMap Prod.snd,
        Discv5.Requirements.PrefixEqual.ARM64.authorized entered a ∧ entered.mem.canRead a 1 = true) ∧
      childTrace.map event = publicEvents entered.pc (Discv5.Requirements.PrefixEqual.ARM64.left entered)
        (Discv5.Requirements.PrefixEqual.ARM64.right entered) (Discv5.Requirements.PrefixEqual.ARM64.bits entered)

theorem run {initial s : State}
    (callee : Discv5.Requirements.PrefixEqual.ARM64.Expected) (entry : Entry initial)
    (cursor : Cursor initial 41 s) (span : (prefixCode initial).Valid)
    (child : Discv5.Requirements.PrefixEqual.ARM64.Entry (enterCall initial s .subnetPrefix)) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧ Cursor initial 42 t ∧
      t.readReg64 .x0 = Discv5.Requirements.PrefixEqual.ARM64.referenceResult
        (enterCall initial s .subnetPrefix) ∧
      (∀ r : BitVec 5, 7 ≤ r.toNat → r ≠ 30#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      trace.length = 1 + Discv5.Requirements.PrefixEqual.ARM64.retirementBudget
        (enterCall initial s .subnetPrefix) ∧ ChildSafety initial s trace := by
  let entered := enterCall initial s .subnetPrefix
  obtain ⟨⟨t, trace, completed, _, budget⟩, _⟩ := callee.termination entered child
  obtain ⟨pc, kept, stack⟩ := callee.abi entered t trace child completed
  obtain ⟨_, childGrants⟩ := callee.memorySafety entered child
  obtain ⟨_, readGrants, fetchGrants⟩ := childGrants t trace completed
  have childReplay : Discv5.Model.PrefixEqual.ARM64.Replay (prefixTarget initial.pc) entered trace t :=
    completed.1
  have tail := inline_prefix entry span childReplay
  have head := retire_call entry .subnetPrefix cursor
  have restoredPC : t.pc = sitePC initial.pc 42 :=
    pc.trans (write_same_lr s initial)
  have mem : t.mem = spilled initial := (congrArg State.mem kept.ambientEq).trans cursor.mem
  have live : t.status = .Running := (congrArg State.status kept.ambientEq).trans cursor.live
  have frame : CoreFrame s entered := core_write s 30 _ _ rfl
  have refOutput := callee.reference entered t trace child completed
  have output : t.readReg64 .x0 = Discv5.Requirements.PrefixEqual.ARM64.referenceResult entered :=
    refOutput
  have steps : ([(⟨sitePC initial.pc 41, none, none⟩ : Access)] ++ trace.map event).length =
      1 + Discv5.Requirements.PrefixEqual.ARM64.retirementBudget entered := by
    rw [List.length_append, List.length_map, budget]
    rfl
  refine ⟨t, _, head.append tail, ⟨restoredPC, live, mem, stack.trans cursor.sp,
    cursor.frame.trans (frame.trans (prefix_frame kept))⟩, output, ?_, steps, ⟨trace, rfl, fetchGrants, readGrants, public_events_of_call callee child completed⟩⟩
  intro r large notLR
  have allowed (q : BitVec 5) (small : q.toNat < 7) : r ≠ q := by
    intro eq
    rw [eq] at large
    omega
  by_cases zero : r = 31#5
  · subst r
    rfl
  · have rr : t.readReg64 (.gpr r) = entered.readReg64 (.gpr r) := by
      simpa only [State.readReg64, show (r == 31#5) = false from beq_eq_false_iff_ne.mpr zero,
        Bool.false_eq_true, if_false] using kept.registers r (allowed 0 (by decide))
        (allowed 1 (by decide)) (allowed 2 (by decide)) (allowed 3 (by decide))
        (allowed 4 (by decide)) (allowed 5 (by decide)) (allowed 6 (by decide))
    exact rr.trans (Discv5.Model.NodeCount.ARM64.write_other s 30 _ _ _ notLR)
where
  write_same_lr (s initial : State) :
      Discv5.Requirements.PrefixEqual.ARM64.returnPC (enterCall initial s .subnetPrefix) =
        sitePC initial.pc 42 :=
    Discv5.Model.NodeCount.ARM64.write_same s 30 _ _ (by decide)

end PrefixCall

end Discv5.IPFits.ARM64
