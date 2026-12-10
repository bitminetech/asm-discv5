import Proofs.Discv5SetEndpointRISCV64PublicChild

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

def saveTrace (p : Placement) (s : Machine) (base : Address) : (n : Nat) → n ≤ 13 → List Event
  | 0, _ => [.caller (observe s (sitePC base 0) (siteAt 0))]
  | n+1, fit =>
    let i : Fin 13 := ⟨n,by omega⟩
    saveTrace p s base n (by omega) ++
      [.caller (observe (pushState p s base n) (sitePC base (saveSite i)) (siteAt (saveSite i)))]

theorem save_trace_replay {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n ≤ 13) :
    Replay p base (link s) s (saveTrace p s base n fit) (pushState p s base n) := by
  induction n with
  | zero => exact allocate_stack entry
  | succ n ih =>
    have head := ih (by omega)
    have tail := spill_one entry n (by omega)
    simpa only [saveTrace,saveSite] using head.append tail

theorem save_trace_length {p : Placement} {s : Machine} {base : Address}
    (n : Nat) (fit : n ≤ 13) : (saveTrace p s base n fit).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [saveTrace,ih (by omega)]

theorem save_trace_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n ≤ 13) :
    ∀ e ∈ saveTrace p s base n fit, EventGranted p s base e := by
  induction n with
  | zero =>
    intro e member
    simp only [saveTrace,List.mem_singleton] at member
    subst e
    exact caller_granted_register_site entry 0 rfl
  | succ n ih =>
    intro e member
    simp only [saveTrace,List.mem_append,List.mem_singleton] at member
    rcases member with earlier | rfl
    · exact ih (by omega) e earlier
    · exact caller_save_granted entry ⟨n,by omega⟩ (push_sp p s base n)

theorem save_trace_no_peer_conflict {p : Placement} {s : Machine} {base peer : Address}
    (entry : Entry p s base) (n : Nat) (fit : n ≤ 13)
    (away : ∀ a, Protected s base a → p.physical a ≠ peer) :
    ∀ e ∈ saveTrace p s base n fit, ∀ a, EventFootprint e a → p.physical a ≠ peer :=
  granted_trace_no_conflict (save_trace_granted entry n fit) away

theorem save_trace_public {p q : Placement} {s t : Machine} {base : Address}
    (same : stackPointer s = stackPointer t) (n : Nat) (fit : n ≤ 13) :
    saveTrace p s base n fit = saveTrace q t base n fit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have localEq : (localStack s).base = (localStack t).base := by simp [localStack,same]
    let i : Fin 13 := ⟨n,by omega⟩
    have spA := push_sp p s base n
    have spB := push_sp q t base n
    have shape := (save_site_shape i).1
    have event : observe (pushState p s base n) (sitePC base (saveSite i)) (siteAt (saveSite i)) =
        observe (pushState q t base n) (sitePC base (saveSite i)) (siteAt (saveSite i)) := by
      simp [observe,shape,baseRegister,spA,spB,localEq]
    simp only [saveTrace]
    rw [ih (by omega),event]

theorem restore_trace_granted {p : Placement} {s start : Machine} {base : Address}
    (entry : Entry p s base)
    (stackReg : start.regs.get? .x2 = some (localStack s).base)
    (n : Nat) (fit : n ≤ 13) :
    ∀ e ∈ restoreTrace s start base n fit, EventGranted p s base e := by
  intro e member
  simp only [restoreTrace,List.mem_map,List.mem_finRange,true_and] at member
  obtain ⟨j,rfl⟩ := member
  let i : Fin 13 := ⟨j.val,by have h := j.isLt; omega⟩
  have indexEq : (⟨63+j.val,by have h := j.isLt; omega⟩ : SiteIndex) = restoreSite i :=
    Fin.ext (by simp [restoreSite,i]; omega)
  have sp := (restored_keep s start base j.val .x2 (.inl rfl)).trans stackReg
  simpa only [indexEq,observation] using caller_restore_granted entry i sp

theorem restore_trace_no_peer_conflict {p : Placement} {s start : Machine} {base peer : Address}
    (entry : Entry p s base) (stackReg : start.regs.get? .x2 = some (localStack s).base)
    (n : Nat) (fit : n ≤ 13)
    (away : ∀ a, Protected s base a → p.physical a ≠ peer) :
    ∀ e ∈ restoreTrace s start base n fit, ∀ a, EventFootprint e a → p.physical a ≠ peer :=
  granted_trace_no_conflict (restore_trace_granted entry stackReg n fit) away

theorem restore_trace_public {s t startA startB : Machine} {base : Address}
    (same : stackPointer s = stackPointer t)
    (spA : startA.regs.get? .x2 = some (localStack s).base)
    (spB : startB.regs.get? .x2 = some (localStack t).base)
    (n : Nat) (fit : n ≤ 13) :
    restoreTrace s startA base n fit = restoreTrace t startB base n fit := by
  have localEq : (localStack s).base = (localStack t).base := by simp [localStack,same]
  unfold restoreTrace
  apply List.map_congr_left
  intro j member
  let i : Fin 13 := ⟨j.val,by have h := j.isLt; omega⟩
  have indexEq : (⟨63+j.val,by have h := j.isLt; omega⟩ : SiteIndex) = restoreSite i :=
    Fin.ext (by simp [restoreSite,i]; omega)
  have stackA := (restored_keep s startA base j.val .x2 (.inl rfl)).trans spA
  have stackB := (restored_keep t startB base j.val .x2 (.inl rfl)).trans spB
  have shape := (restore_site_shape i).1
  simp only [indexEq,observation]
  simp [observe,shape,baseRegister,stackA,stackB,localEq]

theorem register_observation_public {s t : Machine} {base : Address} (i : SiteIndex)
    (noData : dataSite i = false) :
    observe s (sitePC base i) (siteAt i) = observe t (sitePC base i) (siteAt i) := by
  unfold dataSite at noData
  unfold observe
  cases h : (siteAt i).scalar <;> simp_all

theorem family_observation_public {s t : Machine} {base : Address}
    (endpoint : s.regs.get? .x18 = t.regs.get? .x18) :
    observe s (sitePC base 17) (siteAt 17) = observe t (sitePC base 17) (siteAt 17) := by
  have shape : (siteAt 17).scalar = .LOAD (8,.Regidx 18,.Regidx 5,false,8) := rfl
  simp [observe,shape,baseRegister,endpoint]

theorem port_observation_public {s t : Machine} {base : Address}
    (endpoint : s.regs.get? .x18 = t.regs.get? .x18) :
    observe s (sitePC base 45) (siteAt 45) = observe t (sitePC base 45) (siteAt 45) := by
  have shape : (siteAt 45).scalar = .LOAD (0,.Regidx 18,.Regidx 5,false,8) := rfl
  simp [observe,shape,baseRegister,endpoint]

end Discv5.SetEndpoint.RISCV64
