import Proofs.Discv5SetEndpointRISCV64StackPrefixes

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.EntrySet.RISCV64 hiding Entry Frame Replay Completed observation siteAt sitePC sites image
open Discv5.EntrySet (scan insertionIndex)
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

private abbrev EAccess := Discv5.EntrySet.RISCV64.Access
private abbrev EEntry := Discv5.EntrySet.RISCV64.Entry
private abbrev wordOK (e : EAccess) := WordEventAligned (.entrySet e)
private abbrev words (trace : List EAccess) := ∀ e ∈ trace, wordOK e

private theorem word_fields {e : EAccess}
    (read : ∀ a, e.read = some (a,8) → a.toNat % 8 = 0)
    (write : ∀ a, e.write = some (a,8) → a.toNat % 8 = 0) : wordOK e := ⟨read,write⟩

private theorem entry_word_single (s : Machine) (base : Address) (i : Discv5.EntrySet.RISCV64.SiteIndex)
    (read : ∀ a, (Discv5.EntrySet.RISCV64.observation s base i).read ≠ some (a,8))
    (write : ∀ a, (Discv5.EntrySet.RISCV64.observation s base i).write ≠ some (a,8)) :
    wordOK (Discv5.EntrySet.RISCV64.observation s base i) :=
  word_fields (fun a h => (read a h).elim) (fun a h => (write a h).elim)

private theorem copy_event_word (e : Discv5.Copy.RISCV64.Access) : wordOK (copyAccess e) := by
  apply word_fields
  · intro a h; cases hRead : e.read <;> simp [copyAccess,hRead] at h
  · intro a h; cases hWrite : e.write <;> simp [copyAccess,hWrite] at h

private theorem entry_words_append {a b : List EAccess} (left : words a) (right : words b) :
    words (a ++ b) := by
  intro e member
  rcases List.mem_append.mp member with ha | hb
  · exact left e ha
  · exact right e hb

private theorem entry_copy_words (trace : List Discv5.Copy.RISCV64.Access) : words (trace.map copyAccess) := by
  intro e member
  obtain ⟨source,_,rfl⟩ := List.mem_map.mp member
  exact copy_event_word source

macro "wordless_entry" : tactic => `(tactic| apply entry_word_single <;> intro a h <;> contradiction)

theorem spill_offset_extend (n : Nat) (fit : n < 13) :
    (BitVec.ofNat 12 (8*n)).signExtend 64 = BitVec.ofNat 64 (8*n) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _ + 13 => omega

private theorem entry_spills_words {p : Placement} {s : Machine} {base : Address}
    (entry : EEntry p s base) (n : Nat) (fit : n ≤ 13) : words (spillsTrace p s base n fit) := by
  induction n with
  | zero =>
    intro e member
    simp only [spillsTrace,List.mem_singleton] at member
    subst e
    wordless_entry
  | succ n ih =>
    rw [spillsTrace]
    apply entry_words_append (ih (by omega))
    intro e member
    simp only [List.mem_singleton] at member
    subst e
    apply word_fields
    · intro a h
      have opcode := (Discv5.EntrySet.RISCV64.spill_opcode n (by omega) ⟨n+1,by omega⟩ rfl).2.2
      simp [Discv5.EntrySet.RISCV64.observation,Discv5.EntrySet.RISCV64.observe,opcode] at h
    · intro a h
      have opcode := (Discv5.EntrySet.RISCV64.spill_opcode n (by omega) ⟨n+1,by omega⟩ rfl).2.2
      have sp := Discv5.Bucket.RISCV64.push_sp p s base n
      have address : a = Discv5.EntrySet.RISCV64.spillSlot s n := by
        simpa [Discv5.EntrySet.RISCV64.observation,Discv5.EntrySet.RISCV64.observe,opcode,spill_offset_extend n (by omega),
          Discv5.EntrySet.RISCV64.baseRegister,sp,Discv5.EntrySet.RISCV64.spillSlot] using h.symm
      rw [address]
      exact (Discv5.EntrySet.RISCV64.spill_slot entry n (by omega)).2

private theorem entry_restore_words {p : Placement} {s start : Machine} {base : Address}
    (entry : EEntry p s base) (sp : start.regs.get? .x2 = some (Discv5.EntrySet.RISCV64.stack s).base)
    (n : Nat) (fit : n ≤ 13) : words (restoresTrace s start base n fit) := by
  induction n with
  | zero => simp [words,restoresTrace]
  | succ n ih =>
    rw [restoresTrace]
    apply entry_words_append (ih (by omega))
    intro e member
    simp only [List.mem_singleton] at member
    subst e
    apply word_fields
    · intro a h
      have opcode := (Discv5.EntrySet.RISCV64.restore_opcode n (by omega) ⟨77+n,by omega⟩ rfl).2.2
      have stack := (Discv5.EntrySet.RISCV64.restored_keep s start base n .x2 (.inl rfl)).trans sp
      have address : a = Discv5.EntrySet.RISCV64.spillSlot s n := by
        simpa [Discv5.EntrySet.RISCV64.observation,Discv5.EntrySet.RISCV64.observe,opcode,spill_offset_extend n (by omega),
          Discv5.EntrySet.RISCV64.baseRegister,stack,Discv5.EntrySet.RISCV64.spillSlot] using h.symm
      rw [address]
      exact (Discv5.EntrySet.RISCV64.spill_slot entry n (by omega)).2
    · intro a h
      have opcode := (Discv5.EntrySet.RISCV64.restore_opcode n (by omega) ⟨77+n,by omega⟩ rfl).2.2
      simp [Discv5.EntrySet.RISCV64.observation,Discv5.EntrySet.RISCV64.observe,opcode] at h

private theorem comparison_words (p : Placement) (s : Machine) (base : Address) (i j fuel : Nat) :
    words (comparisonTrace p s base i j fuel) := by
  induction fuel generalizing j with
  | zero => simp [words,comparisonTrace]
  | succ fuel ih =>
    rw [comparisonTrace]
    dsimp only
    split
    · intro e h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl <;> wordless_entry
    · split
      · intro e h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl <;> wordless_entry
      · have pair : words (comparePairTrace s base i j) := by
          intro e h
          simp only [comparePairTrace,List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | wordless_entry | exact word_fields (by intro a h; simp [slotLengthEvent] at h) (by intro a h; simp [slotLengthEvent] at h)
        split
        · apply entry_words_append pair
          intro e h
          simp only [List.mem_singleton] at h
          subst e
          wordless_entry
        · split
          · apply entry_words_append pair
            intro e h
            simp only [List.mem_cons,List.not_mem_nil,or_false] at h
            rcases h with rfl | rfl <;> wordless_entry
          · apply entry_words_append (entry_words_append pair _ ) (ih (j+1))
            intro e h
            simp only [List.mem_cons,List.not_mem_nil,or_false] at h
            rcases h with rfl | rfl | rfl | rfl <;> wordless_entry

private theorem scan_words (p : Placement) (s : Machine) (base : Address) (i fuel : Nat) :
    words (scanPublicTrace p s base i fuel) := by
  induction fuel generalizing i with
  | zero =>
    intro e h
    simp only [scanPublicTrace,List.mem_singleton] at h
    subst e
    wordless_entry
  | succ fuel ih =>
    rw [scanPublicTrace]
    split
    · apply entry_words_append
      · unfold slotPublicTrace
        apply entry_words_append _ (comparison_words p s base i 0 _)
        intro e h
        simp only [probeSetupTrace,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | wordless_entry | exact word_fields (by intro a h; simp [slotLengthEvent] at h) (by intro a h; simp [slotLengthEvent] at h)
      · split
        · apply entry_words_append _ (ih (i+1))
          intro e h
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl | rfl <;> wordless_entry
        · simp [words]
    · intro e h
      simp only [List.mem_singleton] at h
      subst e
      wordless_entry

private theorem entry_compare_start_words {p : Placement} {s : Machine} {base : Address}
    (entry : EEntry p s base) : words (setupTrace s base ++ scanStartTrace s base) := by
  intro e h
  simp only [setupTrace,scanStartTrace,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try wordless_entry
  apply word_fields
  · intro a eq
    change some (countAddress s,8) = some (a,8) at eq
    simp only [Option.some.injEq,Prod.mk.injEq,and_true] at eq
    subst a
    exact count_aligned entry
  · intro a eq; contradiction

private theorem shift_words (s : Machine) (base : Address) (j fuel : Nat) :
    words (shiftLoopTrace s base j fuel) := by
  induction fuel generalizing j with
  | zero =>
    intro e h
    simp only [shiftLoopTrace,List.mem_singleton] at h
    subst e
    wordless_entry
  | succ fuel ih =>
    rw [shiftLoopTrace,shiftRoundTrace]
    apply entry_words_append _ (ih (j - 1))
    rw [List.append_assoc]
    exact entry_words_append (by
      intro e h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> wordless_entry)
      (entry_words_append (entry_copy_words _) (by
        intro e h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl <;> wordless_entry))

private theorem reserve_words {p : Placement} {s : Machine} {base : Address}
    (entry : EEntry p s base) (i n : Nat) (same : Bool) : words (reserveTrace s base i n same) := by
  unfold reserveTrace
  split
  · simp [words]
  · apply entry_words_append
    · split
      · intro e h
        simp only [spaceDecisionTrace,if_true,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl <;> wordless_entry
      · apply entry_words_append _ (shift_words s base n (n - i))
        intro e h
        simp only [spaceDecisionTrace,if_false,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl <;> wordless_entry
    · intro e h
      simp only [countCommitTrace,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl
      · wordless_entry
      · apply word_fields
        · intro a eq; contradiction
        · intro a eq
          change some (countAddress s,8) = some (a,8) at eq
          simp only [Option.some.injEq,Prod.mk.injEq,and_true] at eq
          subst a
          exact count_aligned entry

private theorem install_words (s : Machine) (base : Address) (i : Nat) :
    words (((prepareTrace s base ++ lengthStoresTrace s base i) ++
      (keyCopyTrace s base i ++ valueCopyTrace s base i)) ++
      [Discv5.EntrySet.RISCV64.observation s base 74,Discv5.EntrySet.RISCV64.observation s base 75]) := by
  apply entry_words_append
  · apply entry_words_append
    · intro e h
      simp only [prepareTrace,lengthStoresTrace,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | wordless_entry | exact word_fields (by intro a h; simp [slotLengthEvent] at h) (by intro a h; simp [slotLengthEvent] at h)
    · unfold keyCopyTrace valueCopyTrace
      apply entry_words_append
      all_goals
        apply entry_words_append
        · intro e h
          simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl | rfl | rfl | rfl <;> wordless_entry
        · exact entry_copy_words _
  · intro e h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> wordless_entry

private theorem full_decision_words (s : Machine) (base : Address) (last : Prop) [Decidable last] :
    words (fullDecisionTrace s base last) := by
  unfold fullDecisionTrace
  split <;> intro e h <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at h <;>
    rcases h with rfl | rfl <;> wordless_entry

private theorem entry_exit_words {p : Placement} {s start : Machine} {base : Address}
    (entry : EEntry p s base) (sp : start.regs.get? .x2 = some (Discv5.EntrySet.RISCV64.stack s).base) :
    words (restoresTrace s start base 13 (by decide) ++
      [Discv5.EntrySet.RISCV64.observation s base 90,Discv5.EntrySet.RISCV64.observation s base 91]) := by
  apply entry_words_append (entry_restore_words entry sp 13 (by decide))
  intro e h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> wordless_entry

private def entrySiteMotion (i : Discv5.EntrySet.RISCV64.SiteIndex) : Option Int :=
  if i = 0 then some (-112) else if i = 90 then some 112 else none

private theorem entry_motion_fields (base : Address) (i : Discv5.EntrySet.RISCV64.SiteIndex)
    (fetch : List (Address × Nat)) (read write : Option (Address × Nat)) :
    entryStackMotion base ⟨Discv5.EntrySet.RISCV64.sitePC base i,fetch,read,write⟩ =
      entrySiteMotion i := by
  have check : ∀ j : Discv5.EntrySet.RISCV64.SiteIndex,
      ((BitVec.ofNat 64 (Discv5.EntrySet.RISCV64.siteAt j).offset = 0#64) ↔ j = 0) ∧
      ((BitVec.ofNat 64 (Discv5.EntrySet.RISCV64.siteAt j).offset = 250#64) ↔ j = 90) := by decide +kernel
  change (if base + _ = base then _ else if base + _ = base + _ then _ else _) = _
  have alloc : base + BitVec.ofNat 64 (Discv5.EntrySet.RISCV64.siteAt i).offset = base ↔ i = 0 := calc
    _ ↔ base + BitVec.ofNat 64 (Discv5.EntrySet.RISCV64.siteAt i).offset = base + 0#64 := by rw [BitVec.add_zero]
    _ ↔ _ := (BitVec.add_right_inj base).trans (check i).1
  simp only [alloc,BitVec.add_right_inj,(check i).2,entrySiteMotion]

private theorem entry_motion_obs (s : Machine) (base : Address) (i : Discv5.EntrySet.RISCV64.SiteIndex) :
    entryStackMotion base (Discv5.EntrySet.RISCV64.observation s base i) = entrySiteMotion i :=
  entry_motion_fields base i _ _ _

macro "entry_motions" : tactic =>
  `(tactic| simp only [List.filterMap_append,List.filterMap_cons,List.filterMap_nil,entry_motion_obs,
    entry_motion_fields,entrySiteMotion] <;> rfl)

private theorem copy_motion {base dst src : Address} {n : Nat} :
    ((Discv5.Copy.RISCV64.publicTrace (Discv5.EntrySet.RISCV64.copyPC base) n dst src).map copyAccess).filterMap
      (entryStackMotion base) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro e seen
  obtain ⟨old,member,rfl⟩ := List.mem_map.mp seen
  obtain ⟨i,fit,pc⟩ := Discv5.Copy.RISCV64.trace_pcs member
  exact copy_stack_motion_eq_none base old fit pc

private theorem spills_motion (p : Placement) (s : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) :
    (spillsTrace p s base n fit).filterMap (entryStackMotion base) = [-112] := by
  induction n with
  | zero => unfold spillsTrace; entry_motions
  | succ n ih =>
    have h0 : (⟨n+1,by omega⟩ : Discv5.EntrySet.RISCV64.SiteIndex) ≠ 0 :=
      fun h => by have eq := congrArg Fin.val h; simp at eq
    have h90 : (⟨n+1,by omega⟩ : Discv5.EntrySet.RISCV64.SiteIndex) ≠ 90 :=
      fun h => by have eq := congrArg Fin.val h; change n+1 = 90 at eq; omega
    simp only [spillsTrace,List.filterMap_append,ih (by omega),List.filterMap_cons,List.filterMap_nil,
      entry_motion_obs,entrySiteMotion,if_neg h0,if_neg h90,List.append_nil]

private theorem restores_motion (s start : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) :
    (restoresTrace s start base n fit).filterMap (entryStackMotion base) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h0 : (⟨77+n,by omega⟩ : Discv5.EntrySet.RISCV64.SiteIndex) ≠ 0 :=
      fun h => by have eq := congrArg Fin.val h; change 77+n = 0 at eq; omega
    have h90 : (⟨77+n,by omega⟩ : Discv5.EntrySet.RISCV64.SiteIndex) ≠ 90 :=
      fun h => by have eq := congrArg Fin.val h; change 77+n = 90 at eq; omega
    simp only [restoresTrace,List.filterMap_append,ih (by omega),List.filterMap_cons,List.filterMap_nil,
      entry_motion_obs,entrySiteMotion,if_neg h0,if_neg h90,List.append_nil]

private theorem compare_motion (p : Placement) (s : Machine) (base : Address) (i j fuel : Nat) :
    (comparisonTrace p s base i j fuel).filterMap (entryStackMotion base) = [] := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    rw [comparisonTrace]
    dsimp only
    split
    · entry_motions
    · split
      · entry_motions
      · split
        · unfold comparePairTrace; entry_motions
        · split
          · unfold comparePairTrace; entry_motions
          · simp only [List.filterMap_append,ih,comparePairTrace,List.append_nil]; entry_motions

private theorem scan_motion (p : Placement) (s : Machine) (base : Address) (i fuel : Nat) :
    (scanPublicTrace p s base i fuel).filterMap (entryStackMotion base) = [] := by
  induction fuel generalizing i with
  | zero => rw [scanPublicTrace]; entry_motions
  | succ fuel ih =>
    rw [scanPublicTrace]
    split
    · have slot : (slotPublicTrace p s base i).filterMap (entryStackMotion base) = [] := by
        simp only [slotPublicTrace,List.filterMap_append,compare_motion,probeSetupTrace,slotLengthEvent,List.append_nil]
        entry_motions
      simp only [List.filterMap_append,slot,List.nil_append]
      split
      · simp only [List.filterMap_append,ih,List.append_nil]; entry_motions
      · rfl
    · entry_motions

private theorem shift_motion (s : Machine) (base : Address) (j fuel : Nat) :
    (shiftLoopTrace s base j fuel).filterMap (entryStackMotion base) = [] := by
  induction fuel generalizing j with
  | zero => rw [shiftLoopTrace]; entry_motions
  | succ fuel ih =>
    simp only [shiftLoopTrace,shiftRoundTrace,List.filterMap_append,ih,copy_motion,List.append_nil]
    entry_motions

private theorem reserve_motion (s : Machine) (base : Address) (i n : Nat) (same : Bool) :
    (reserveTrace s base i n same).filterMap (entryStackMotion base) = [] := by
  unfold reserveTrace
  split
  · rfl
  · simp only [List.filterMap_append,countCommitTrace]
    split
    · simp only [spaceDecisionTrace,if_true]; entry_motions
    · simp only [spaceDecisionTrace,if_false,List.filterMap_append,shift_motion,List.append_nil]
      entry_motions

private theorem install_motion (s : Machine) (base : Address) (i : Nat) :
    ((((prepareTrace s base ++ lengthStoresTrace s base i) ++
      (keyCopyTrace s base i ++ valueCopyTrace s base i)) ++
      [Discv5.EntrySet.RISCV64.observation s base 74,Discv5.EntrySet.RISCV64.observation s base 75]).filterMap
        (entryStackMotion base)) = [] := by
  simp only [prepareTrace,lengthStoresTrace,keyCopyTrace,valueCopyTrace,List.filterMap_append,copy_motion,List.append_nil]
  entry_motions

private theorem exit_motion (s start : Machine) (base : Address) :
    ((restoresTrace s start base 13 (by decide) ++
      [Discv5.EntrySet.RISCV64.observation s base 90,Discv5.EntrySet.RISCV64.observation s base 91]).filterMap
      (entryStackMotion base)) = [112] := by
  simp only [List.filterMap_append,restores_motion,List.nil_append]
  entry_motions

private theorem full_motion (s : Machine) (base : Address) (last : Prop) [Decidable last] :
    (fullDecisionTrace s base last).filterMap (entryStackMotion base) = [] := by
  unfold fullDecisionTrace
  split <;> entry_motions

theorem completed_entry_words_and_motion {p : Placement} {s t : Machine} {base : Address} {trace : List EAccess}
    (entry : EEntry p s base) (done : Discv5.EntrySet.RISCV64.Completed base s t trace) :
    (∀ e ∈ trace, WordEventAligned (.entrySet e)) ∧
      trace.filterMap (entryStackMotion base) = [-112,112] := by
  have checked := _root_.RISCV64.discv5_copy.equal
  obtain ⟨head,a,path,headShape,exit⟩ := public_scan_from_entry entry
  have headWords : words head := by
    rw [headShape,List.append_assoc (spillsTrace p s base 13 (by decide))]
    exact entry_words_append (entry_words_append (entry_spills_words entry 13 (by decide))
      (entry_compare_start_words entry)) (scan_words p s base 0 (count p s))
  have headMotion : head.filterMap (entryStackMotion base) = [-112] := by
    rw [headShape]
    simp only [List.filterMap_append,spills_motion,scan_motion,setupTrace,scanStartTrace,List.append_nil]
    entry_motions
  by_cases success : (scan (input p s).key (oldEntries p s)).2 = true ∨ count p s < Discv5.EntrySet.capacity
  · have fit : insertionIndex (oldEntries p s) (input p s).key < 16 := by
      rcases success with same | room
      · have h := chosen_found same
        have bound := entry.countBound
        simp [Discv5.EntrySet.capacity] at bound
        omega
      · have h := chosen_bound p s
        simp [Discv5.EntrySet.capacity] at room
        omega
    have space : (scan (input p s).key (oldEntries p s)).2 = false → count p s < Discv5.EntrySet.capacity := by
      intro missing
      rcases success with same | room
      · simp [missing] at same
      · exact room
    obtain ⟨r,b,reserve,ready,reserveShape⟩ := reserve_public entry checked exit (chosen_bound p s) space
    obtain ⟨ins,c,install,cursor,spill,installShape⟩ := install_before_restore entry checked ready fit
    obtain ⟨finish,last,returned⟩ := restore_complete_witness entry cursor.frame
      (by simpa [restorePC,Discv5.EntrySet.RISCV64.sitePC,Discv5.EntrySet.RISCV64.siteAt,Discv5.EntrySet.RISCV64.sites]
        using cursor.pc) cursor.stack spill
    have canonical := ((path.append reserve).append install).append last
    have shape := (Discv5.EntrySet.RISCV64.replay_trace_unique entry done.1 done.2 canonical returned).1
    rw [shape]
    refine ⟨entry_words_append (entry_words_append (entry_words_append headWords
      (reserveShape.symm ▸ reserve_words entry _ _ _)) (installShape.symm ▸ install_words s base _))
      (entry_exit_words entry cursor.stack),?_⟩
    rw [List.filterMap_append,exit_motion,List.filterMap_append,installShape,install_motion,
      List.filterMap_append,headMotion,reserveShape,reserve_motion]
    rfl
  · have missing : (scan (input p s).key (oldEntries p s)).2 = false := by
      cases h : (scan (input p s).key (oldEntries p s)).2 <;> simp_all
    have full : count p s = Discv5.EntrySet.capacity := by have bound := entry.countBound; omega
    rw [missing] at exit
    obtain ⟨r,b,decision,_,shape,cur,mem,_⟩ := public_full_decision entry exit full
    obtain ⟨one,next⟩ := cur.addAt (j := (77 : Discv5.EntrySet.RISCV64.SiteIndex)) entry .x10 .zero 0 1 rfl rfl rfl
    have spill : Discv5.EntrySet.RISCV64.SpillIntact p s b := by intro addr _; exact congrArg (fun m => m[(p.physical addr).toNat]?) mem
    obtain ⟨finish,last,returned⟩ := restore_complete_witness entry next.frame
      (by simpa [restorePC,Discv5.EntrySet.RISCV64.sitePC,Discv5.EntrySet.RISCV64.siteAt,Discv5.EntrySet.RISCV64.sites]
        using next.pc) next.stack (Discv5.EntrySet.RISCV64.SpillIntact.same spill rfl)
    have canonical := ((path.append decision).append one).append last
    rw [(Discv5.EntrySet.RISCV64.replay_trace_unique entry done.1 done.2 canonical returned).1]
    refine ⟨entry_words_append (entry_words_append (entry_words_append headWords
      (shape.symm ▸ full_decision_words s base _)) ?_) (entry_exit_words entry next.stack),?_⟩
    · intro e h
      simp only [List.mem_singleton] at h
      subst e
      wordless_entry
    · rw [List.filterMap_append,exit_motion,List.filterMap_append,List.filterMap_append,
        headMotion,shape,full_motion]
      entry_motions

theorem completed_entry_words {p : Placement} {s t : Machine} {base : Address} {trace : List EAccess}
    (entry : EEntry p s base) (done : Discv5.EntrySet.RISCV64.Completed base s t trace) :
    ∀ e ∈ trace, WordEventAligned (.entrySet e) :=
  (completed_entry_words_and_motion entry done).1

theorem completed_entry_motion {p : Placement} {s t : Machine} {base : Address} {trace : List EAccess}
    (entry : EEntry p s base) (done : Discv5.EntrySet.RISCV64.Completed base s t trace) :
    trace.filterMap (entryStackMotion base) = [-112,112] :=
  (completed_entry_words_and_motion entry done).2

end Discv5.SetEndpoint.RISCV64
