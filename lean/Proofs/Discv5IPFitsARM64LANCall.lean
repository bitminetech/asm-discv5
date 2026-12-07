import Proofs.Discv5IPFitsARM64CallLoans
import Requirements.Discv5IPLANARM64

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

namespace LANCall

abbrev Checked := Equal IPLAN.ARM64.requirements

def event (e : IPLAN.ARM64.Observation) : Access := ⟨e.pc, e.read, none⟩

set_option maxHeartbeats 900000 in
private theorem compatible (base child : Address) (s : State) (i : Instr)
    (member : i ∈ IPLAN.ARM64.instructions) :
    (program base).evalInst i s = (IPLAN.ARM64.program child).evalInst i s ∧
    observe s i = event (IPLAN.ARM64.observe s i) := by
  simp only [IPLAN.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨rfl, rfl⟩

theorem inline_lan {initial s t : State} {stop : Address} {trace : List IPLAN.ARM64.Observation}
    (entry : Entry initial)
    (run : IPLAN.ARM64.Replay (lanTarget initial.pc) stop s trace t)
    (grants : ∀ e ∈ trace, e.instruction ∈ IPLAN.ARM64.instructions ∧
      (lanCode initial).Contains e.pc) :
    Replay initial.pc (returnPC initial) s (trace.map event) t := by
  induction run with
  | done => exact .done _
  | @next before final i tail live _ fetched _ ih =>
    obtain ⟨member, inside⟩ := grants (IPLAN.ARM64.observe before i) (by simp)
    change (lanCode initial).Contains before.pc at inside
    have agrees := compatible initial.pc (lanTarget initial.pc) before i member
    simp only [List.map_cons, ← agrees.2]
    have childRest := ih (fun e h => grants e (List.mem_cons_of_mem _ h))
    exact .next live (fun eq => entry.returnOutside _ (by simp) (eq ▸ inside)) fetched (Or.inr (Or.inl member))
      (agrees.1.symm ▸ childRest)

private theorem keep_read {s t : State} (kept : IPLAN.ARM64.kept t = IPLAN.ARM64.kept s)
    (r : BitVec 5) (large : 7 ≤ r.toNat) (not9 : r ≠ 9#5) :
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have reg := congrArg (fun x : State => x.readReg64 (.gpr r)) kept
  have protect : ¬(r.toNat ≤ 6 ∨ r = 9#5) := by
    intro cases
    exact cases.elim (by omega) not9
  simpa only [IPLAN.ARM64.kept, State.readReg64, RegFile.read, protect, if_false] using reg

private theorem lan_frame {s t : State} (kept : IPLAN.ARM64.kept t = IPLAN.ARM64.kept s) :
    CoreFrame s t := by
  have ambientEq := congrArg ARM64.ambient kept
  refine ⟨ambientEq, ?_⟩
  intro i preserved
  have allowed (r : BitVec 5) (h : clobbered r = true) : i ≠ r := by
    intro same
    subst i
    rw [h] at preserved
    contradiction
  apply keep_read kept i _ (allowed 9 rfl)
  apply Nat.le_of_not_gt
  intro small
  have values : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨
      i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 := by omega
  rcases values with eq | eq | eq | eq | eq | eq | eq
  · exact allowed 0 rfl (BitVec.eq_of_toNat_eq eq)
  · exact allowed 1 rfl (BitVec.eq_of_toNat_eq eq)
  · exact allowed 2 rfl (BitVec.eq_of_toNat_eq eq)
  · exact allowed 3 rfl (BitVec.eq_of_toNat_eq eq)
  · exact allowed 4 rfl (BitVec.eq_of_toNat_eq eq)
  · exact allowed 5 rfl (BitVec.eq_of_toNat_eq eq)
  · exact allowed 6 rfl (BitVec.eq_of_toNat_eq eq)

theorem enter {initial s : State} (entry : Entry initial)
    (site : CallSite) (target : site.target initial.pc = lanTarget initial.pc)
    (cursor : Cursor initial site.site s)
    (p : Address) (arg : s.readReg64 .x0 = p) (inputValid : (Region.mk p 32).Valid)
    (grant : (spilled initial).canRead (p + 8) 24 = true)
    (family : (spilled initial).read64 (p + 8) = 4 ∨ (spilled initial).read64 (p + 8) = 6) :
    IPLAN.ARM64.Entry (enterCall initial s site) := by
  let t := enterCall initial s site
  have ep : IPLAN.ARM64.endpoint t = p := (write_other s 30 0 _ _ (by decide)).trans arg
  have mem : t.mem = spilled initial := cursor.mem
  have pc : t.pc = lanTarget initial.pc := target
  have link : IPLAN.ARM64.link t = sitePC initial.pc site.resume := write_same s 30 _ _ (by decide)
  have granted := resume_grant entry site cursor
  refine ⟨?_, cursor.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc, mem]
    exact lan_image_spill entry
  · change (Region.mk t.pc 212).Valid
    rw [pc]
    exact lan_code_valid entry
  · rw [ep]
    exact inputValid
  · change t.mem.canRead (IPLAN.ARM64.endpoint t + 8) 24 = true
    rw [ep, mem]
    exact grant
  · unfold IPLAN.ARM64.family
    rw [ep, mem]
    exact family
  · change s.sp.toNat % 16 = 0
    rw [cursor.sp]
    exact stack_aligned entry
  · rw [link]
    exact granted.1
  · rw [link]
    exact granted.2
  · change ¬(Region.mk t.pc 212).Contains (IPLAN.ARM64.link t)
    rw [pc, link]
    exact resume_outside_lan entry site

structure PublicCall where
  pc : Address
  endpoint : Address
  family : Address
  address : IPLAN.AddressBytes
  sp : Address
  link : Address

def publicCall (s : State) : PublicCall :=
  ⟨s.pc, IPLAN.ARM64.endpoint s, IPLAN.ARM64.family s, IPLAN.ARM64.address s, s.sp, IPLAN.ARM64.link s⟩

def Rep (view : PublicCall) (trace : List IPLAN.ARM64.Observation) : Prop :=
  ∃ s final, publicCall s = view ∧ IPLAN.ARM64.Entry s ∧ IPLAN.ARM64.Completed s final trace

noncomputable def publicEvents (view : PublicCall) : List Access := by
  classical
  exact if witness : ∃ trace, Rep view trace then (Classical.choose witness).map event else []

private theorem public_events_of_call (callee : Checked) {s final : State}
    {trace : List IPLAN.ARM64.Observation} (entry : IPLAN.ARM64.Entry s)
    (finished : IPLAN.ARM64.Completed s final trace) :
    publicEvents (publicCall s) = trace.map event := by
  classical
  let view := publicCall s
  have witness : ∃ events, Rep view events := ⟨trace, s, final, rfl, entry, finished⟩
  have chosen := Classical.choose_spec witness
  obtain ⟨other, returned, key, valid, complete⟩ := chosen
  have same : IPLAN.ARM64.PublicEq other s := ⟨congrArg PublicCall.pc key,
    congrArg PublicCall.endpoint key, congrArg PublicCall.family key,
    congrArg (fun k : PublicCall => k.address.first) key,
    congrArg (fun k : PublicCall => k.address.last) key,
    congrArg PublicCall.sp key, congrArg PublicCall.link key⟩
  have equal := (callee.publicTrace other s returned final _ _ valid entry same complete finished).1
  change publicEvents view = _
  unfold publicEvents
  rw [dif_pos witness, equal]

def ChildSafety (initial s : State) (site : CallSite) (trace : List Access) : Prop :=
  ∃ childTrace : List IPLAN.ARM64.Observation,
    trace = [⟨sitePC initial.pc site.site, none, none⟩] ++ childTrace.map event ∧
      (∀ observation ∈ childTrace, IPLAN.ARM64.Granted (enterCall initial s site) observation) ∧
      childTrace.map event = publicEvents (publicCall (enterCall initial s site))

theorem run {initial s : State} (callee : Checked) (entry : Entry initial)
    (site : CallSite) (target : site.target initial.pc = lanTarget initial.pc)
    (cursor : Cursor initial site.site s)
    (child : IPLAN.ARM64.Entry (enterCall initial s site)) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧ Cursor initial site.resume t ∧
      t.readReg64 .x0 = IPLAN.reference (IPLAN.ARM64.family (enterCall initial s site))
        (IPLAN.ARM64.address (enterCall initial s site)) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r ≠ 30#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      trace.length ≤ 34 ∧ ChildSafety initial s site trace := by
  let entered := enterCall initial s site
  obtain ⟨t, trace, completed, budget, _, _, _⟩ := callee.termination entered child
  obtain ⟨pc, kept⟩ := callee.abi entered t trace child completed
  obtain ⟨grants, mem⟩ := callee.memorySafety entered t trace child completed
  have entryPC : entered.pc = lanTarget initial.pc := target
  have childReplay := completed.1
  rw [entryPC] at childReplay
  have tail := inline_lan entry childReplay (fun e h => by
    obtain ⟨member, execute, _⟩ := grants e h
    have contains := (execute 0 (by decide)).1
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at contains
    change (Region.mk entered.pc 212).Contains e.pc at contains
    rw [entryPC] at contains
    exact ⟨member, contains⟩)
  have restoredPC : t.pc = sitePC initial.pc site.resume :=
    pc.trans (write_same s 30 _ _ (by decide))
  have frame : CoreFrame s entered := core_write s 30 _ _ rfl
  have steps : ([(⟨sitePC initial.pc site.site, none, none⟩ : Access)] ++ trace.map event).length ≤ 34 := by
    rw [List.length_append, List.length_map, List.length_singleton]
    omega
  refine ⟨t, _, (retire_call entry site cursor).append tail,
    ⟨restoredPC, completed.2.2, mem.trans cursor.mem, (congrArg State.sp kept).trans cursor.sp,
      cursor.frame.trans (frame.trans (lan_frame kept))⟩,
    callee.reference entered t trace child completed, ?_, steps, ⟨trace, rfl, grants, (public_events_of_call callee child completed).symm⟩⟩
  intro r large notLR
  have not9 : r ≠ 9#5 := fun eq => by rw [eq] at large; exact (by decide : ¬19 ≤ (9#5).toNat) large
  exact (keep_read kept r (by omega) not9).trans (write_other s 30 _ _ _ notLR)

end LANCall

end Discv5.IPFits.ARM64
