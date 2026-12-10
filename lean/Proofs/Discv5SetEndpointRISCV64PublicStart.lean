import Proofs.Discv5SetEndpointRISCV64NativeObserved

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement word_regs)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def setupPublicTrace (p : Placement) (s : Machine) (base : Address) : List Event :=
  saveTrace p s base 13 (by decide) ++
    [.caller (observation s base 14),.caller (observation s base 15),.caller (observation s base 16)]

private theorem pushed_input_public (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (sp : r ≠ .x2) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    unfold pushState allocation
    simp only [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,read_put_other _ _ _ _ sp]
  | succ n ih =>
    simp only [pushState,read_put_other _ _ _ _ pc,word_regs,read_put_other _ _ _ _ next]
    exact ih

theorem setup_arguments_public {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, Replay p base (link s) s (setupPublicTrace p s base) t ∧ Cursor p s base 17 t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧
      t.regs.get? .x18 = some (endpointAddress s) ∧ t.regs.get? .x22 = some 0 ∧
      SavedPresent t ∧ t.mem = (spillMemory p s 13).mem := by
  let trace := saveTrace p s base 13 (by decide)
  have start := save_trace_replay entry 13 (by decide)
  let u := pushState p s base 13
  have c : Cursor p s base 14 u :=
    ⟨prologue_frame entry 13 (by decide),push_pc p s base 13,push_sp p s base 13⟩
  have reg10 : u.regs.get? .x10 = some (stateAddress s) :=
    (pushed_input_public p s base 13 .x10 (by decide) (by decide) (by decide)).trans entry.stateReg
  have reg11 : u.regs.get? .x11 = some (endpointAddress s) :=
    (pushed_input_public p s base 13 .x11 (by decide) (by decide) (by decide)).trans entry.endpointReg
  obtain ⟨a,ca⟩ := c.moveAt (j := (15 : SiteIndex)) entry .x9 .x10 (stateAddress s)
    (by simpa [prepared,Gpr.read,read_put_other] using reg10) rfl rfl
  obtain ⟨b,cb⟩ := ca.moveAt (j := (16 : SiteIndex)) entry .x18 .x11 (endpointAddress s)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg11) rfl rfl
  obtain ⟨d,cd⟩ := cb.addAt (j := (17 : SiteIndex)) entry .x22 .zero 0 0 rfl rfl rfl
  have observed (i : SiteIndex) (clean : dataSite i = false) (t : Machine) :
      observation t base i = observation s base i := register_observation_public i clean
  have run := (((start.append a).append b).append d)
  simp only [observed 14 rfl,observed 15 rfl,observed 16 rfl] at run
  refine ⟨_,?_,cd,?_,?_,?_,?_,?_⟩
  · simpa only [setupPublicTrace, List.append_assoc, List.singleton_append] using run
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]
  · exact (((push_saved_present entry 13).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  exact push_mem p s base 13



theorem setup_public_trace_equal {p q : Placement} {s t : Machine} {base : Address}
    (stack : stackPointer s = stackPointer t) : setupPublicTrace p s base = setupPublicTrace q t base := by
  have a := save_trace_public (p := p) (q := q) (base := base) stack 13 (by decide)
  have b : observation s base 14 = observation t base 14 := register_observation_public 14 rfl
  have c : observation s base 15 = observation t base 15 := register_observation_public 15 rfl
  have d : observation s base 16 = observation t base 16 := register_observation_public 16 rfl
  simp only [setupPublicTrace,a,b,c,d]

end Discv5.SetEndpoint.RISCV64
