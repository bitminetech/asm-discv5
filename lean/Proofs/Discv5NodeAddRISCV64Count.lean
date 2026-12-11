import Proofs.Discv5NodeAddRISCV64RootPeer
import Proofs.Discv5NodeAddRISCV64CountPeer
import Proofs.Discv5NodeAddRISCV64CountAlignedTrace
import Proofs.Discv5NodeAddRISCV64CopyPrepare
import Equal.Discv5NodeCountRISCV64
import Proofs.Discv5NodeAddRISCV64SavedPresence

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem count_frame {p : Placement} {s t u : Machine} (frame : Frame p s t)
    (preserves : Discv5.Model.NodeCount.RISCV64.Preserves t u) :
    Frame p s u := by
  refine ⟨⟨⟨?_, preserves.tags.trans frame.1.1.tags, preserves.output.trans frame.1.1.effects,
    preserves.counter.trans frame.1.1.cycles, preserves.choice.trans frame.1.1.choices⟩,
    frame.1.2.trans (.same preserves.memory)⟩, ?_⟩
  · intro r kept
    have fixed : Discv5.Model.NodeCount.RISCV64.writable r = false := by
      cases r <;> first | rfl | contradiction
    exact (preserves.registers r fixed).trans (frame.1.1.registers r kept)
  · intro physical outside
    rw [preserves.memory]
    exact frame.2 physical outside

private theorem count_code {base a : Address}
    (within : (childCode base .count).Contains a) : Text base a :=
  ⟨childCode base .count, by simp [codeRegions], within⟩

private theorem count_replay {p : Placement} {s t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {trace : List Discv5.Model.NodeCount.RISCV64.Observation}
    (replay : Discv5.Model.NodeCount.RISCV64.Replay (childPC base .count) t trace u) :
    Replay base (continuation s) t (trace.map countAccess) u := by
  induction replay with
  | done => exact .done _
  | next site member pc fetch decode retire _ rest =>
    have bound := (Discv5.Model.NodeCount.RISCV64.site_bounds member).2.2
    have len : Discv5.Model.NodeCount.RISCV64.linkedBytes.length ≤
        Discv5.Model.NodeCount.RISCV64.executableExtent := by decide +kernel
    have text : Text base (childPC base .count + BitVec.ofNat 64 site.offset) :=
      count_code (offset_in_region (entry.textValid (childCode base .count) (by simp [codeRegions]))
        (show site.offset < Discv5.Model.NodeCount.RISCV64.executableExtent by omega))
    have running : _ ≠ some (continuation s) :=
      fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ text)
    exact .next running (.count (.next site member pc fetch decode retire (.done _))) rest

private theorem count_replay_safe {p : Placement} {s initial t u : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    {trace : List Discv5.Model.NodeCount.RISCV64.Observation}
    (run : Discv5.Model.NodeCount.RISCV64.Replay (childPC base .count) t trace u)
    (head : ∃ pre, Discv5.Model.NodeCount.RISCV64.Replay (childPC base .count) initial pre t)
    (safe : ∀ v pre, Discv5.Model.NodeCount.RISCV64.Replay (childPC base .count) initial pre v →
      SafeAt p s v)
    (granted : ∀ e ∈ trace, EventGranted p s base (countAccess e)) :
    SafeReplay p s base t (trace.map countAccess) u := by
  induction run with
  | done =>
    obtain ⟨pre,earlier⟩ := head
    exact .done (safe _ pre earlier)
  | next site member pc fetch decode retire rest ih =>
    obtain ⟨pre,earlier⟩ := head
    have actual := Discv5.Model.NodeCount.RISCV64.Replay.next site member pc fetch decode retire (.done _)
    have prior := earlier.trans actual
    have first := SafeReplay.singleton (safe _ pre earlier) (safe _ _ prior)
      (granted _ (List.mem_cons_self ..)) (count_replay entry actual)
    exact first.append (ih ⟨_,prior⟩ (fun e listed => granted e (List.mem_cons_of_mem _ listed)))

theorem count_run {p : Placement} {s t : Machine} {base : Address} {offset : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (ready : Discv5.Requirements.NodeCount.RISCV64.Entry (view p t) t)
    (pc : t.regs.get? .PC = some (childPC base .count))
    (ra : t.regs.get? .x1 = some (resumePC base offset))
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (input : ∀ a,
      (Discv5.Requirements.NodeCount.RISCV64.scratchExtent t).Contains a ∨
        (Discv5.Requirements.NodeCount.RISCV64.tableExtent (view p t) t).Contains a → Readable p s a) :
    ∃ (u : Machine) (trace : List Discv5.Bucket.RISCV64.Access), Replay base (continuation s) t trace u ∧
      Frame p s u ∧ trace.length ≤ Discv5.Requirements.NodeCount.RISCV64.bound ∧
      u.regs.get? .PC = some (resumePC base offset) ∧
      Discv5.Model.NodeCount.RISCV64.Preserves t u ∧
      Discv5.Requirements.NodeCount.RISCV64.returnValues u =
        Discv5.Requirements.NodeCount.RISCV64.referenceResult (view p t) t ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      ∃ events, Discv5.Requirements.NodeCount.RISCV64.Completed t u events ∧ trace = events.map countAccess := by
  have equal := RISCV64.discv5_node_count.equal
  obtain ⟨⟨u,trace,done,bound⟩,_⟩ := equal.termination (view p t) t ready
  obtain ⟨returned,preserved⟩ := equal.abi _ _ _ _ ready done
  have result := equal.reference _ _ _ _ ready done
  have actual := done.1
  have childPC : Discv5.Model.NodeCount.RISCV64.pc t = childPC base .count := by
    simp [Discv5.Model.NodeCount.RISCV64.pc,pc]
  have link : Discv5.Model.NodeCount.RISCV64.link t = resumePC base offset := by
    simp [Discv5.Model.NodeCount.RISCV64.link,ra]
  rw [childPC] at actual
  rw [link] at returned
  obtain ⟨prefix_frame, footprint⟩ := equal.memorySafety (view p t) t ready
  obtain ⟨reads,fetches⟩ := footprint u trace done
  have allSafe (v : Machine) (pre : List Discv5.Model.NodeCount.RISCV64.Observation)
      (prior : Discv5.Model.NodeCount.RISCV64.Replay (RISCV64.childPC base .count) t pre v) : SafeAt p s v := by
    have protect := prefix_frame v pre (childPC.symm ▸ prior)
    exact ⟨stack_at_depth entry (n := 144) (by decide) ((protect.registers .x2 rfl).trans sp),
      count_frame frame protect⟩
  have allGranted (event : Discv5.Model.NodeCount.RISCV64.Observation) (listed : event ∈ trace) :
      EventGranted p s base (countAccess event) := by
    refine ⟨?_,?_,?_⟩
    · intro a w has i fit
      obtain ⟨span, allowed⟩ := fetches event listed (a,w) has
      have belongs := span i fit
      unfold Discv5.Requirements.NodeCount.RISCV64.codeExtent at belongs
      rw [childPC] at belongs
      exact ⟨count_code belongs,allowed i fit⟩
    · intro a w has i fit
      have observed : (a,w) ∈ trace.filterMap Discv5.Model.NodeCount.RISCV64.Observation.data :=
        List.mem_filterMap.mpr ⟨event,listed,has⟩
      obtain ⟨_, grant, allowed⟩ := reads (a,w) observed
      have belongs := grant.elim (fun scratch => Or.inl (scratch i fit)) (fun table => Or.inr (table i fit))
      exact ⟨input _ belongs,allowed i fit⟩
    · intro _ _ impossible
      cases impossible
  have checked := count_replay_safe entry actual ⟨[],.done _⟩ allSafe allGranted
  have commutes := count_peer_replay entry frame actual allGranted
    (fun _ present _ read => count_aligned_trace ready done present read)
  exact ⟨u,_,checked.replay,count_frame frame preserved,by simpa using bound,returned,preserved,result,
    ⟨checked,commutes⟩,trace,done,rfl⟩

inductive CountPhase where
  | members | replacements
  deriving DecidableEq

def CountPhase.start : CountPhase → Nat
  | .members => 148
  | .replacements => 170

def CountPhase.offset : CountPhase → Nat
  | .members => 154
  | .replacements => 176

def CountPhase.kind : CountPhase → BitVec 12
  | .members => 1
  | .replacements => 2

private def CountPhase.site (phase : CountPhase) (offset : Fin 4) : SiteIndex :=
  ⟨(match phase with | .members => 56 | .replacements => 65) + offset.val, by
    have fit := offset.isLt
    cases phase
    · change 56 + offset.val < 125; omega
    · change 65 + offset.val < 125; omega⟩

private def CountPhase.displacement : CountPhase → BitVec 21
  | .members => -810
  | .replacements => -832

def countPrepareTrace (base : Address) (phase : CountPhase) : List Discv5.Bucket.RISCV64.Access :=
  [quietEvent base (phase.site 0), quietEvent base (phase.site 1),
    quietEvent base (phase.site 2), quietEvent base (phase.site 3)]

theorem count_prepared {p : Placement} {s t : Machine} {base bucket : Address} {phase : CountPhase}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t) (present : SavedPresence t)
    (atPC : t.regs.get? .PC = some (base + BitVec.ofNat 64 phase.start))
    (ctx : t.regs.get? .x26 = some (scratchBase s))
    (label : t.regs.get? .x20 = some bucket)
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    ∃ u trace, (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧ trace.length = 4 ∧ Frame p s u ∧ SavedPresence u ∧
      u.regs.get? .PC = some (childPC base .count) ∧ u.regs.get? .x1 = some (resumePC base phase.offset) ∧
      u.regs.get? .x10 = some (scratchBase s) ∧ u.regs.get? .x11 = some bucket ∧
      u.regs.get? .x12 = some (phase.kind.signExtend 64) ∧ u.mem = t.mem ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x20 ∨ r = .x26 → u.regs.get? r = t.regs.get? r) ∧ trace = countPrepareTrace base phase := by
  let a := registerStep base (phase.site 0) t (.Regidx 10) (scratchBase s)
  let b := registerStep base (phase.site 1) a (.Regidx 11) bucket
  let d := registerStep base (phase.site 2) b (.Regidx 12) (phase.kind.signExtend 64)
  let u := entered base .count (siteAt (phase.site 3)).offset d
  have fa : Frame p s a := register_frame frame _ _ (by decide)
  have fb : Frame p s b := register_frame fa _ _ (by decide)
  have fd : Frame p s d := register_frame fb _ _ (by decide)
  have start : t.regs.get? .PC = some (sitePC base (phase.site 0)) := by cases phase <;> exact atPC
  have pa : a.regs.get? .PC = some (sitePC base (phase.site 1)) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by cases phase <;> decide)))
  have pb : b.regs.get? .PC = some (sitePC base (phase.site 2)) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by cases phase <;> decide)))
  have pd : d.regs.get? .PC = some (sitePC base (phase.site 3)) :=
    (register_pc _ _ _ _ _).trans (congrArg some (following base _ _ (by cases phase <;> decide)))
  have a20 : a.regs.get? .x20 = some bucket :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans label
  have first := move_register entry frame (phase.site 0) start (.Regidx 26) (.Regidx 10) _ (by cases phase <;> rfl) ctx
  have second := move_register entry fa (phase.site 1) pa (.Regidx 20) (.Regidx 11) _ (by cases phase <;> rfl) a20
  have third := add_register_immediate entry fb (phase.site 2) pb (.Regidx 0) (.Regidx 12) phase.kind 0
    (by cases phase <;> rfl) rfl
  change NativeStep base b _ (registerStep base (phase.site 2) b (.Regidx 12) (0#64 + phase.kind.signExtend 64)) at third
  rw [BitVec.zero_add] at third
  obtain ⟨call,post,loc,link,mem⟩ := invoke entry fd (phase.site 3) pd .count phase.displacement
    (by cases phase <;> rfl) (by cases phase <;> rfl) (by cases phase <;> rfl)
  have linked : (siteAt (phase.site 3)).offset = phase.offset := by cases phase <;> rfl
  have returned : u.regs.get? .x1 = some (resumePC base phase.offset) :=
    link.trans (congrArg (fun offset => some (resumePC base offset)) linked)
  have aSP : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans sp
  have bSP : b.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans aSP
  have dSP : d.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans bSP
  have enteredSP : u.regs.get? .x2 = some (localStack s).base := by
    unfold u entered
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    exact dSP
  have safe := SafeReplay.callerLocal entry (phase.site 0) frame sp start (by cases phase <;> rfl)
    (by cases phase <;> rfl) first
    (SafeReplay.callerLocal entry (phase.site 1) fa aSP pa (by cases phase <;> rfl)
      (by cases phase <;> rfl) second
      (SafeReplay.callerLocal entry (phase.site 2) fb bSP pb (by cases phase <;> rfl)
        (by cases phase <;> rfl) third
        (SafeReplay.callerLocal entry (phase.site 3) fd dSP pd (by cases phase <;> rfl)
          (by cases phase <;> rfl) call
          (.done ⟨stack_at_depth entry (n := 144) (by decide) enteredSP,post⟩))))
  have peers := PeerReplay.callerLocal entry (phase.site 0) frame start (by cases phase <;> rfl)
    (by cases phase <;> rfl) first
    (PeerReplay.callerLocal entry (phase.site 1) fa pa (by cases phase <;> rfl)
      (by cases phase <;> rfl) second
      (PeerReplay.callerLocal entry (phase.site 2) fb pb (by cases phase <;> rfl)
        (by cases phase <;> rfl) third
        (PeerReplay.callerLocal entry (phase.site 3) fd pd (by cases phase <;> rfl)
          (by cases phase <;> rfl) call (.done _))))
  refine ⟨u,_,⟨safe,peers⟩,rfl,post,
    (((present.step _ _ _ _).step _ _ _ _).step _ _ _ _).enter _ .count _,loc,returned,?_,?_,?_,?_,?_,?_⟩
  · unfold u entered d b a
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [registerStep,read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · unfold u entered d b
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [registerStep,read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · unfold u entered d
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    rw [registerStep,read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _
  · exact mem.trans ((register_memory _ _ _ _ _).trans
      ((register_memory _ _ _ _ _).trans (register_memory _ _ _ _ _)))
  · intro r fixed
    rcases fixed with rfl | rfl | rfl | rfl | rfl <;>
      unfold u entered d b a <;>
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
        register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

  · cases phase <;> rfl

end Discv5.NodeAdd.RISCV64
