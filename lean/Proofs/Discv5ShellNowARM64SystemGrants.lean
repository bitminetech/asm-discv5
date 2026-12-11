import Proofs.Discv5ShellNowARM64SystemRun
import Proofs.Discv5ShellSockaddrARM64Memory

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Span slice)
open Discv5.ENREndpoint.ARM64 (canRead_slice)

set_option maxHeartbeats 4500000
set_option maxRecDepth 7500

private theorem main_exec {target : Target} {api : Address} {s : State} (entry : Entry target api s)
    (site : Nat) (inside : site < (words target).length) :
    ((Span s.pc (image target).length (sitePC s.pc site) 4) ∨
      Span (importPC target s.pc) 12 (sitePC s.pc site) 4) ∧
      s.mem.canExec (sitePC s.pc site) 4 = true := by
  refine ⟨Or.inl ?_, (entry.main ⟨site,inside⟩).2.1⟩
  apply slice
  rw [image_length]
  omega

private theorem stub_exec {target : Target} {api : Address} {s : State} (entry : Entry target api s)
    (site : Nat) (inside : site < 3) :
    ((Span s.pc (image target).length (sitePC (importPC target s.pc) site) 4) ∨
      Span (importPC target s.pc) 12 (sitePC (importPC target s.pc) site) 4) ∧
      s.mem.canExec (sitePC (importPC target s.pc) site) 4 = true := by
  have length : (importWords target).length = 3 := by cases target <;> decide +kernel
  refine ⟨Or.inr (slice (by omega)), (entry.imported ⟨site,length ▸ inside⟩).2.1⟩

private theorem no_access {target : Target} {api : Address} {s : State} {pc : Address}
    (grant : ((Span s.pc (image target).length pc 4) ∨ Span (importPC target s.pc) 12 pc 4) ∧
        s.mem.canExec pc 4 = true) :
    Granted target api s ⟨pc, none, none, none⟩ := by
  exact ⟨fun _ => grant, fun _ _ h => by contradiction, fun _ _ h => by contradiction,
    fun _ h => by contradiction⟩

private theorem main_quiet {target : Target} {api : Address} {s : State} (entry : Entry target api s)
    (site : Nat) (inside : site < (words target).length) :
    Granted target api s ⟨sitePC s.pc site, none, none, none⟩ :=
  no_access (main_exec entry site inside)

private theorem stub_quiet {target : Target} {api : Address} {s : State} (entry : Entry target api s)
    (site : Nat) (inside : site < 3) :
    Granted target api s ⟨sitePC (importPC target s.pc) site, none, none, none⟩ :=
  no_access (stub_exec entry site inside)

private theorem load_slot {target : Target} {api : Address} {s : State} (entry : Entry target api s) :
    Granted target api s ⟨sitePC (importPC target s.pc) 1, some (slot target s.pc,8), none, none⟩ := by
  refine ⟨fun _ => stub_exec entry 1 (by decide), ?_, fun _ _ h => by contradiction,
    fun _ h => by contradiction⟩
  intro a width eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨?_, entry.readSlot⟩
  cases target
  · exact Or.inr (Or.inl (fun i hi => ⟨i,hi,rfl⟩))
  · exact Or.inr (fun i hi => ⟨i,hi,rfl⟩)

private theorem boundary_grant {target : Target} {api : Address} {s : State} (entry : Entry target api s) :
    Granted target api s ⟨api, none, boundaryWrite target (output s), some (clockCall target)⟩ := by
  refine ⟨fun h => by contradiction, fun _ _ h => by contradiction, ?_, ?_⟩
  · intro a width h
    cases target
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨Or.inr (fun i hi => ⟨i,hi,rfl⟩), (output_permissions entry).2⟩
    · contradiction
  · intro call eq
    exact ⟨(Option.some.inj eq).symm,rfl⟩

private theorem output_grant {api : Address} {s : State} (entry : Entry .windows api s) :
    Granted .windows api s ⟨sitePC s.pc 8, some (output s,8), none, none⟩ := by
  refine ⟨fun _ => main_exec entry 8 (by decide +kernel), ?_, fun _ _ h => by contradiction,
    fun _ h => by contradiction⟩
  intro a width h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨Or.inr (Or.inr (fun i hi => ⟨i,hi,rfl⟩)), (output_permissions entry).1⟩

private theorem stack_store {target : Target} {api : Address} {s : State} (entry : Entry target api s)
    (site off : Nat) (inside : site < (words target).length) (fit : off + 16 ≤ 64) :
    Granted target api s ⟨sitePC s.pc site, none, some (stack s + BitVec.ofNat 64 off,16), none⟩ := by
  refine ⟨fun _ => main_exec entry site inside, fun _ _ h => by contradiction, ?_,
    fun _ h => by contradiction⟩
  intro a width eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨?_, stack_writable entry (frame_refl s) off 16 fit⟩
  cases target
  · exact Or.inl (slice fit)
  · exact slice fit

private theorem stack_load {target : Target} {api : Address} {s : State} (entry : Entry target api s)
    (site off : Nat) (inside : site < (words target).length) (fit : off + 16 ≤ 64) :
    Granted target api s ⟨sitePC s.pc site, some (stack s + BitVec.ofNat 64 off,16), none, none⟩ := by
  refine ⟨fun _ => main_exec entry site inside, ?_, fun _ _ h => by contradiction, fun _ h => by contradiction⟩
  intro a width eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  refine ⟨?_, canRead_slice _ _ _ _ _ fit (saved_stack_read entry)⟩
  cases target <;> exact Or.inl (slice fit)

private theorem stack_initial {target : Target} {api : Address} {s : State}
    (entry : Entry target api s) :
    Granted target api s ⟨sitePC s.pc 0, none, some (stack s,16), none⟩ := by
  have grant := stack_store entry 0 0 (by have := min_words target; omega) (by decide)
  change Granted target api s ⟨sitePC s.pc 0, none, some (stack s + 0#64,16), none⟩ at grant
  rwa [BitVec.add_zero] at grant

private theorem stack_final {target : Target} {api : Address} {s : State}
    (entry : Entry target api s) :
    Granted target api s ⟨sitePC s.pc (leaveSite target + 3), some (stack s,16), none, none⟩ := by
  have inside : leaveSite target + 3 < (words target).length := by cases target <;> decide +kernel
  have grant := stack_load entry (leaveSite target + 3) 0 inside (by decide)
  change Granted target api s ⟨sitePC s.pc (leaveSite target + 3), some (stack s + 0#64,16), none, none⟩ at grant
  rwa [BitVec.add_zero] at grant

theorem trace_granted {target : Target} {api : Address} {s : State} (entry : Entry target api s)
    (event : Observation) (member : event ∈ trace target api s) : Granted target api s event := by
  cases target
  · simp only [trace, prologueTrace, callTrace, prepareTrace, importTrace, adjustTrace, epilogueTrace,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 |
      h15 | h16 | h17 | h18 | h19 | h20
    all_goals subst event
    · exact stack_initial entry
    · exact main_quiet entry 1 (by decide +kernel)
    · exact stack_store entry 2 16 (by decide +kernel) (by decide)
    · exact stack_store entry 3 32 (by decide +kernel) (by decide)
    · exact stack_store entry 4 48 (by decide +kernel) (by decide)
    · exact main_quiet entry 5 (by decide +kernel)
    · exact main_quiet entry 6 (by decide +kernel)
    · exact main_quiet entry 7 (by decide +kernel)
    · exact stub_quiet entry 0 (by decide +kernel)
    · exact load_slot entry
    · exact stub_quiet entry 2 (by decide +kernel)
    · exact boundary_grant entry
    · exact output_grant entry
    · exact main_quiet entry 9 (by decide +kernel)
    · exact main_quiet entry 10 (by decide +kernel)
    · exact main_quiet entry 11 (by decide +kernel)
    · exact stack_load entry 12 48 (by decide +kernel) (by decide)
    · exact stack_load entry 13 32 (by decide +kernel) (by decide)
    · exact stack_load entry 14 16 (by decide +kernel) (by decide)
    · exact stack_final entry
    · exact main_quiet entry 16 (by decide +kernel)
  · simp only [trace, prologueTrace, callTrace, prepareTrace, importTrace, adjustTrace, epilogueTrace, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
    all_goals subst event
    · exact stack_initial entry
    · exact main_quiet entry 1 (by decide +kernel)
    · exact stack_store entry 2 16 (by decide +kernel) (by decide)
    · exact stack_store entry 3 32 (by decide +kernel) (by decide)
    · exact stack_store entry 4 48 (by decide +kernel) (by decide)
    · exact main_quiet entry 5 (by decide +kernel)
    · exact main_quiet entry 6 (by decide +kernel)
    · exact stub_quiet entry 0 (by decide +kernel)
    · exact load_slot entry
    · exact stub_quiet entry 2 (by decide +kernel)
    · exact boundary_grant entry
    · exact main_quiet entry 7 (by decide +kernel)
    · exact main_quiet entry 8 (by decide +kernel)
    · exact main_quiet entry 9 (by decide +kernel)
    · exact stack_load entry 10 48 (by decide +kernel) (by decide)
    · exact stack_load entry 11 32 (by decide +kernel) (by decide)
    · exact stack_load entry 12 16 (by decide +kernel) (by decide)
    · exact stack_final entry
    · exact main_quiet entry 14 (by decide +kernel)

end Discv5.ShellNow.ARM64.System
