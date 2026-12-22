import Proofs.Discv5ShellEndpointLinuxRISCV64Contract

namespace Discv5.ShellEndpoint.LinuxRISCV64

open Discv5.ENREndpoint.RISCV64 (writeRAM)

set_option linter.unusedSimpArgs false

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

private theorem patch_preserves {place : Placement} {initial s : Machine} {a : Address}
    (b : BitVec 8) (peer : Peer place initial a) :
    Stable place (pc initial) (source initial) s (patch s a b) := by
  refine ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩, MetadataFrame.insert peer.1 _, ?_⟩
  intro v borrowed
  have apart : (place.backing v).toNat ≠ a.toNat :=
    fun eq => peer.2.1 v borrowed (BitVec.eq_of_toNat_eq eq)
  simp [patch, Std.ExtHashMap.getElem?_insert, Ne.symm apart]

private theorem registers_equal {s t : Machine} {rf : Registers}
    (sameS : agrees s rf) (sameT : agrees t rf)
    (pcEq : s.regs.get? .PC = t.regs.get? .PC)
    (nextEq : s.regs.get? .nextPC = t.regs.get? .nextPC)
    (unchanged : ∀ r, volatile r = false → s.regs.get? r = t.regs.get? r) :
    s.regs = t.regs := by
  apply Std.ExtDHashMap.ext_get?
  intro reg
  by_cases kept : volatile reg = false
  · exact unchanged reg kept
  cases reg <;> simp only [volatile, not_true_eq_false] at kept
  all_goals first
    | contradiction
    | exact pcEq
    | exact nextEq
    | exact (sameS .t0).trans (sameT .t0).symm
    | exact (sameS .a0).trans (sameT .a0).symm
    | exact (sameS .t1).trans (sameT .t1).symm
    | exact (sameS .t2).trans (sameT .t2).symm
    | exact (sameS .t3).trans (sameT .t3).symm
    | exact (sameS .t4).trans (sameT .t4).symm

private theorem insertIndependently (s : Machine) (p a : Address) (v b : BitVec 8) (apart : p ≠ a) :
    (patch (patch s p v) a b).mem = (patch (patch s a b) p v).mem := by
  unfold patch
  apply Std.ExtHashMap.ext_getElem?
  intro q
  have different : p.toNat ≠ a.toNat := fun h => apart (BitVec.eq_of_toNat_eq h)
  simp only [Std.ExtHashMap.getElem?_insert]
  by_cases left : q = p.toNat
  · subst q
    simp [different, Ne.symm different]
  · by_cases right : q = a.toNat
    · subst q
      simp [different, Ne.symm different]
    · simp [Ne.symm left, Ne.symm right]

private theorem writeRAM_peer (s : Machine) (p a : Address) (b : BitVec 8) (w : Nat)
    (data : BitVec (8 * w)) (away : ∀ i < w, p + BitVec.ofNat 64 i ≠ a) :
    (writeRAM (patch s a b) p w data).mem = (patch (writeRAM s p w data) a b).mem := by
  have valid (i : Nat) (present : i ∈ List.range w) := away i (List.mem_range.mp present)
  unfold writeRAM
  change (List.range w).foldl _ (patch s a b).mem = ((List.range w).foldl _ s.mem).insert a.toNat b
  generalize eq : List.range w = indices at valid ⊢
  clear eq away
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons]
    let x := p + BitVec.ofNat 64 i
    let byte := (data >>> (8 * i)).setWidth 8
    have same := insertIndependently s x a byte b (valid i (List.mem_cons_self ..))
    change tail.foldl _ (patch (patch s a b) x byte).mem =
      (tail.foldl _ (patch s x byte).mem).insert a.toNat b
    rw [← same]
    exact ih (patch s x byte) (fun j member => valid j (List.mem_cons_of_mem _ member))

private theorem effect_peer {place : Placement} {initial s : Machine} (entry : Entry place initial)
    (op : Option Store) (grant : WriteGranted (destination initial) op)
    (a : Address) (b : BitVec 8) (peer : Peer place initial a) :
    (storeEffect place (patch s a b) op).mem = (patch (storeEffect place s op) a b).mem := by
  cases op with
  | none => rfl
  | some w =>
    apply writeRAM_peer
    intro i hi eq
    have cont := entry.boundary.storeContiguous w.virtual w.width grant.1 grant.2.1 grant.2.2 i hi
    exact peer.2.2 ⟨_, grant.2.2 i hi, cont.trans eq⟩

private theorem same_patch {place : Placement} {b : BitVec 8} {base stop a : Address}
    {initial s t altered : Machine} {i : Slot} {rf : Registers}
    (entry : Entry place initial) (peer : Peer place initial a)
    (grant : WriteGranted (destination initial) ((localAt i).write rf))
    (left : StepFacts place base stop i rf s t)
    (right : StepFacts place base stop i rf (patch s a b) altered) :
    altered = patch t a b := by
  have regs : altered.regs = t.regs :=
    registers_equal right.known left.known (right.pc.trans left.pc.symm) (right.next.trans left.next.symm)
      fun r keep => (right.kept.registers r keep).trans (left.kept.registers r keep).symm
  have memory : altered.mem = (patch t a b).mem := by
    rw [right.memory, effect_peer entry _ grant a b peer]
    change (storeEffect place s ((localAt i).write rf)).mem.insert a.toNat b = t.mem.insert a.toNat b
    rw [left.memory]
  have tags : altered.tags = t.tags := right.kept.tags.trans left.kept.tags.symm
  have writes : altered.sailOutput = t.sailOutput := right.kept.output.trans left.kept.output.symm
  have cycles : altered.cycleCount = t.cycleCount := right.kept.counter.trans left.kept.counter.symm
  have choice : altered.choiceState = t.choiceState := right.kept.choice.trans left.kept.choice.symm
  cases altered
  cases t
  simp_all [patch]

private theorem patch_step {place : Placement} {initial s t : Machine} {i : Slot} {rf : Registers}
    (entry : Entry place initial)
    (a : Address) (b : BitVec 8) (peer : Peer place initial a)
    (stable : Stable place (pc initial) (source initial) initial s)
    (known : agrees s rf) (atPC : s.regs.get? .PC = some (sitePC (pc initial) i))
    (atLink : rf .ra = link initial) (loan : ReadGranted (source initial) ((localAt i).read rf))
    (grant : WriteGranted (destination initial) ((localAt i).write rf))
    (head : StepFacts place (pc initial) (link initial) i rf s t) :
    Replay (pc initial) (link initial) (patch s a b)
      [observationAt (pc initial) ⟨i, (localAt i).read rf, (localAt i).write rf⟩] (patch t a b) := by
  have joined := stable.trans (patch_preserves (s := s) b peer)
  have known' : agrees (patch s a b) rf := by
    intro r
    have same := known r
    cases r <;> exact same
  have atPC' : (patch s a b).regs.get? .PC = some (sitePC (pc initial) i) := atPC
  obtain ⟨after, step⟩ := at_site entry.environment joined i rf known' atPC' atLink loan grant
  exact (same_patch entry peer grant head step) ▸ step.replay

theorem Script.patch_all {place : Placement} {initial s t : Machine} {events : List Footprint}
    (run : Script place (pc initial) (source initial) (destination initial) (link initial) initial s events t)
    (entry : Entry place initial)
    (a : Address) (b : BitVec 8) (peer : Peer place initial a) :
    Replay (pc initial) (link initial) (patch s a b) (events.map (observationAt (pc initial))) (patch t a b) := by
  induction run with
  | done => exact .done _
  | next i rf stable known atPC atLink loan grant head _ ih =>
    exact (patch_step entry a b peer stable known atPC atLink loan grant head).append ih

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

theorem Script.patch_suffix {place : Placement} {initial s t mid : Machine}
    {events : List Footprint} {before after : List Observation}
    (run : Script place (pc initial) (source initial) (destination initial) (link initial) initial s events t)
    (entry : Entry place initial)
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
  | next i rf stable known atPC atLink loan grant head tail ih =>
    cases prefixRun with
    | done =>
      simp only [List.nil_append] at order
      exact order ▸ (patch_step entry a b peer stable known atPC atLink loan grant head).append
        (tail.patch_all entry a b peer)
    | @next start middle last remaining j listed pos beforeExit fetched decoded retired rest =>
      have more := Replay.next j listed pos beforeExit fetched decoded retired rest
      obtain ⟨same, suffix⟩ := head.replay.head_from more
      exact ih suffix (List.cons.inj order).2

end Discv5.ShellEndpoint.LinuxRISCV64
