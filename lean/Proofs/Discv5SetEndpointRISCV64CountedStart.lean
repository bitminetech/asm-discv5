import Proofs.Discv5SetEndpointRISCV64PublicPrologue

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement word_regs)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem pushed_input_count (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (sp : r ≠ .x2) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    unfold pushState allocation
    simp only [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,read_put_other _ _ _ _ sp]
  | succ n ih =>
    simp only [pushState,read_put_other _ _ _ _ pc,word_regs,read_put_other _ _ _ _ next]
    exact ih

theorem setup_arguments_count {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay p base (link s) s trace t ∧ trace.length = 17 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Cursor p s base 17 t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧
      t.regs.get? .x18 = some (endpointAddress s) ∧ t.regs.get? .x22 = some 0 ∧
      SavedPresent t ∧ t.mem = (spillMemory p s 13).mem := by
  let trace := saveTrace p s base 13 (by decide)
  have start := save_trace_replay entry 13 (by decide)
  let u := pushState p s base 13
  have c : Cursor p s base 14 u :=
    ⟨prologue_frame entry 13 (by decide),push_pc p s base 13,push_sp p s base 13⟩
  have reg10 : u.regs.get? .x10 = some (stateAddress s) :=
    (pushed_input_count p s base 13 .x10 (by decide) (by decide) (by decide)).trans entry.stateReg
  have reg11 : u.regs.get? .x11 = some (endpointAddress s) :=
    (pushed_input_count p s base 13 .x11 (by decide) (by decide) (by decide)).trans entry.endpointReg
  obtain ⟨a,ca⟩ := c.moveAt (j := (15 : SiteIndex)) entry .x9 .x10 (stateAddress s)
    (by simpa [prepared,Gpr.read,read_put_other] using reg10) rfl rfl
  obtain ⟨b,cb⟩ := ca.moveAt (j := (16 : SiteIndex)) entry .x18 .x11 (endpointAddress s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg11) rfl rfl
  obtain ⟨d,cd⟩ := cb.addAt (j := (17 : SiteIndex)) entry .x22 .zero 0 0 rfl rfl rfl
  refine ⟨_,_,((start.append a).append b).append d,?_,?_,cd,?_,?_,?_,?_,?_⟩
  · simp [trace,save_trace_length,List.length_append]
  · intro e member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with ((old | rfl) | rfl) | rfl
    · exact save_trace_granted entry 13 (by decide) e old
    · exact caller_granted_register_site entry 14 rfl
    · exact caller_granted_register_site entry 15 rfl
    · exact caller_granted_register_site entry 16 rfl
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]
  · exact (((push_saved_present entry 13).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  exact push_mem p s base 13


end Discv5.SetEndpoint.RISCV64
