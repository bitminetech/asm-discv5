import Proofs.Discv5IPLANRISCV64Contract

namespace Discv5.IPLAN.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

private theorem patch_preserves {place : Placement} {initial s : Machine} {a : Address}
    (b : BitVec 8) (peer : Peer place initial a) :
    Stable place (pc initial) (endpoint initial) s (patch s a b) := by
  refine ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, RAMFrame.insert peer.1 _, ?_⟩
  intro v borrowed
  have apart : (place.backing v).toNat ≠ a.toNat :=
    fun eq => peer.2 v borrowed (BitVec.eq_of_toNat_eq eq)
  simp [patch, Std.ExtHashMap.getElem?_insert, Ne.symm apart]

private theorem same_patch {place : Placement} {b : BitVec 8} {base stop a : Address}
    {s t altered : Machine} {i : Slot} {rf : Registers} {available : List GPR}
    (left : PartialStepFacts place base stop i rf available s t)
    (right : PartialStepFacts place base stop i rf available (patch s a b) altered) :
    altered = patch t a b := by
  have gpr (r : GPR) : r.read altered = r.read t := by
    by_cases written : r ∈ (localAt i).destinations
    · exact (right.known r (List.mem_append_left _ written)).trans
        (left.known r (List.mem_append_left _ written)).symm
    · exact (right.untouched r written).trans (left.untouched r written).symm
  have regs : altered.regs = t.regs := by
    apply Std.ExtDHashMap.ext_get?
    intro reg
    by_cases kept : writable reg = false
    · exact (right.kept.registers reg kept).trans (left.kept.registers reg kept).symm
    cases reg <;> simp only [writable, not_true_eq_false] at kept
    all_goals first
      | contradiction
      | exact right.pc.trans left.pc.symm
      | exact right.next.trans left.next.symm
      | exact gpr .t0
      | exact gpr .a0
      | exact gpr .a1
      | exact gpr .a2
      | exact gpr .a3
      | exact gpr .a4
      | exact gpr .a5
      | exact gpr .a6
  have memory : altered.mem = (patch t a b).mem := by
    rw [right.memory]
    change s.mem.insert a.toNat b = t.mem.insert a.toNat b
    rw [left.memory]
  have tags : altered.tags = t.tags := right.kept.tags.trans left.kept.tags.symm
  have writes : altered.sailOutput = t.sailOutput := right.kept.output.trans left.kept.output.symm
  have cycles : altered.cycleCount = t.cycleCount := right.kept.counter.trans left.kept.counter.symm
  have choice : altered.choiceState = t.choiceState := right.kept.choice.trans left.kept.choice.symm
  cases altered
  cases t
  simp_all [patch]

private theorem patch_step {place : Placement} {initial s t : Machine} {i : Slot} {rf : Registers} {available : List GPR}
    (env : Environment place (pc initial) (endpoint initial) (link initial) initial)
    (a : Address) (b : BitVec 8) (peer : Peer place initial a)
    (stable : Stable place (pc initial) (endpoint initial) initial s)
    (known : AgreesOn s rf available) (zero : GPR.zero ∈ available)
    (sources : ∀ r ∈ (localAt i).sources, r ∈ available) (atPC : s.regs.get? .PC = some (sitePC (pc initial) i))
    (atLink : rf .ra = link initial) (loan : ReadGranted (endpoint initial) ((localAt i).read rf))
    (head : PartialStepFacts place (pc initial) (link initial) i rf available s t) :
    Replay (pc initial) (link initial) (patch s a b)
      [observationAt (pc initial) ⟨i, (localAt i).read rf⟩] (patch t a b) := by
  have joined := stable.trans (patch_preserves (s := s) b peer)
  have known' : AgreesOn (patch s a b) rf available := by
    intro r member
    have same := known r member
    cases r <;> exact same
  have atPC' : (patch s a b).regs.get? .PC = some (sitePC (pc initial) i) := atPC
  obtain ⟨after, step⟩ := at_site_on env joined i rf available known' zero sources atPC' atLink loan
  exact (same_patch head step) ▸ step.replay

theorem PartialScript.patch_all {place : Placement} {initial s t : Machine} {events : List Footprint}
    (run : PartialScript place (pc initial) (endpoint initial) (link initial) initial s events t)
    (env : Environment place (pc initial) (endpoint initial) (link initial) initial)
    (a : Address) (b : BitVec 8) (peer : Peer place initial a) :
    Replay (pc initial) (link initial) (patch s a b) (events.map (observationAt (pc initial))) (patch t a b) := by
  induction run with
  | done => exact .done _
  | next i rf available stable known zero sources atPC atLink loan head _ ih =>
    exact (patch_step env a b peer stable known zero sources atPC atLink loan head).append ih

theorem Replay.head_from {base stop : Address} {s mid t : Machine}
    {e e' : Observation} {rest : List Observation}
    (one : Replay base stop s [e] mid) (more : Replay base stop s (e' :: rest) t) :
    e = e' ∧ Replay base stop mid rest t := by
  cases one with
  | next i member atPC _ _ _ retired empty =>
    cases empty
    cases more with
    | next j member' atPC' _ _ _ retired' tail =>
      cases same_site member member' (Option.some.inj (atPC.symm.trans atPC'))
      cases EStateM.Result.ok.inj (retired.symm.trans retired') |>.2
      exact ⟨rfl, tail⟩

theorem PartialScript.patch_suffix {place : Placement} {initial s t mid : Machine}
    {events : List Footprint} {before after : List Observation}
    (run : PartialScript place (pc initial) (endpoint initial) (link initial) initial s events t)
    (env : Environment place (pc initial) (endpoint initial) (link initial) initial)
    (a : Address) (b : BitVec 8) (peer : Peer place initial a)
    (prefixRun : Replay (pc initial) (link initial) s before mid)
    (order : events.map (observationAt (pc initial)) = before ++ after) :
    Replay (pc initial) (link initial) (patch mid a b) after (patch t a b) := by
  induction run generalizing mid before after with
  | done =>
    cases prefixRun with
    | done =>
      have none : after = [] := by simpa using order.symm
      subst after
      exact .done _
    | next _ _ _ _ _ _ _ _ => simp at order
  | next i rf available stable known zero sources atPC atLink loan head tail ih =>
    cases prefixRun with
    | done =>
      simp only [List.nil_append] at order
      exact order ▸ (patch_step env a b peer stable known zero sources atPC atLink loan head).append
        (tail.patch_all env a b peer)
    | @next start middle last remaining j listed pos beforeExit fetched decoded retired rest =>
      have more := Replay.next j listed pos beforeExit fetched decoded retired rest
      obtain ⟨same, suffix⟩ := head.replay.head_from more
      exact ih suffix (List.cons.inj order).2

end Discv5.IPLAN.RISCV64
