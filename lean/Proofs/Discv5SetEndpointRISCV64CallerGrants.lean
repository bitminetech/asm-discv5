import Proofs.Discv5SetEndpointRISCV64ChildGrants

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem caller_granted {p : Placement} {initial current : Machine} {base : Address}
    (entry : Entry p initial base) (i : SiteIndex)
    (readable : ∀ a n, (observe current (sitePC base i) (siteAt i)).read = some (a,n) →
      ∀ j < n, Readable initial base (a + BitVec.ofNat 64 j))
    (writable : ∀ a n, (observe current (sitePC base i) (siteAt i)).write = some (a,n) →
      ∀ j < n, Writable initial (a + BitVec.ofNat 64 j)) :
    CallerGranted p initial base (observe current (sitePC base i) (siteAt i)) := by
  refine ⟨?_,?_,?_⟩
  · intro g member j hj
    exact caller_granules_granted entry i member j hj
  · intro a n event j hj
    have loan := readable a n event j hj
    exact ⟨loan,entry.platform.readGrant _ loan⟩
  · intro a n event j hj
    have loan := writable a n event j hj
    exact ⟨loan,entry.platform.writeGrant _ loan⟩

theorem caller_granted_no_data {p : Placement} {initial current : Machine} {base : Address}
    (entry : Entry p initial base) (i : SiteIndex)
    (read : (observe current (sitePC base i) (siteAt i)).read = none)
    (write : (observe current (sitePC base i) (siteAt i)).write = none) :
    CallerGranted p initial base (observe current (sitePC base i) (siteAt i)) := by
  apply caller_granted entry i
  · intro a n h
    rw [read] at h
    contradiction
  · intro a n h
    rw [write] at h
    contradiction

def dataSite (i : SiteIndex) : Bool :=
  match (siteAt i).scalar with
  | .LOAD _ | .STORE _ => true
  | _ => false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem data_sites (i : SiteIndex) :
    dataSite i = true ↔ i.val ∈ [1,2,3,4,5,6,7,8,9,10,11,12,13,17,45,63,64,65,66,67,68,69,70,71,72,73,74,75] := by
  exact (by decide +kernel : ∀ j : SiteIndex,
    dataSite j = true ↔ j.val ∈ [1,2,3,4,5,6,7,8,9,10,11,12,13,17,45,63,64,65,66,67,68,69,70,71,72,73,74,75]) i

theorem caller_granted_register_site {p : Placement} {initial current : Machine} {base : Address}
    (entry : Entry p initial base) (i : SiteIndex) (noData : dataSite i = false) :
    CallerGranted p initial base (observe current (sitePC base i) (siteAt i)) := by
  apply caller_granted_no_data entry i
  · unfold dataSite at noData
    unfold observe
    cases h : (siteAt i).scalar <;> simp_all
  · unfold dataSite at noData
    unfold observe
    cases h : (siteAt i).scalar <;> simp_all

theorem caller_family_load_granted {p : Placement} {initial current : Machine} {base : Address}
    (entry : Entry p initial base) (address : current.regs.get? .x18 = some (endpointAddress initial)) :
    CallerGranted p initial base (observe current (sitePC base 17) (siteAt 17)) := by
  apply caller_granted entry 17
  · intro a n event j hj
    simp [observe,siteAt,sites,baseRegister,address,Discv5.Action.RISCV64.scalar] at event
    obtain ⟨rfl,rfl⟩ := event
    apply endpoint_readable
    simpa using endpoint_span entry 8 8 (by decide) j hj
  · intro a n event
    change (none : Option (Address × Nat)) = some (a,n) at event
    contradiction

theorem caller_port_load_granted {p : Placement} {initial current : Machine} {base : Address}
    (entry : Entry p initial base) (address : current.regs.get? .x18 = some (endpointAddress initial)) :
    CallerGranted p initial base (observe current (sitePC base 45) (siteAt 45)) := by
  apply caller_granted entry 45
  · intro a n event j hj
    simp [observe,siteAt,sites,baseRegister,address,Discv5.Action.RISCV64.scalar] at event
    obtain ⟨rfl,rfl⟩ := event
    apply endpoint_readable
    simpa using endpoint_span entry 0 8 (by decide) j hj
  · intro a n event
    change (none : Option (Address × Nat)) = some (a,n) at event
    contradiction

def saveSite (n : Fin 13) : SiteIndex := ⟨n.val + 1, by omega⟩
def saveSource (n : Fin 13) : regidx :=
  match (siteAt (saveSite n)).scalar with
  | .STORE (_,src,_,_) => src
  | _ => .Regidx 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem save_site_shape (n : Fin 13) :
    (siteAt (saveSite n)).scalar =
      .STORE (BitVec.ofNat 12 (8*n.val),saveSource n,.Regidx 2,8) ∧
    (BitVec.ofNat 12 (8*n.val)).signExtend 64 = BitVec.ofNat 64 (8*n.val) := by
  have range : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 5 ∨ n.val = 6 ∨ n.val = 7 ∨ n.val = 8 ∨ n.val = 9 ∨ n.val = 10 ∨ n.val = 11 ∨ n.val = 12 := by have h := n.isLt; omega
  rcases range with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · have eq : n = ⟨0,by decide⟩ := Fin.ext h0; subst n; constructor <;> rfl
  · have eq : n = ⟨1,by decide⟩ := Fin.ext h1; subst n; constructor <;> rfl
  · have eq : n = ⟨2,by decide⟩ := Fin.ext h2; subst n; constructor <;> rfl
  · have eq : n = ⟨3,by decide⟩ := Fin.ext h3; subst n; constructor <;> rfl
  · have eq : n = ⟨4,by decide⟩ := Fin.ext h4; subst n; constructor <;> rfl
  · have eq : n = ⟨5,by decide⟩ := Fin.ext h5; subst n; constructor <;> rfl
  · have eq : n = ⟨6,by decide⟩ := Fin.ext h6; subst n; constructor <;> rfl
  · have eq : n = ⟨7,by decide⟩ := Fin.ext h7; subst n; constructor <;> rfl
  · have eq : n = ⟨8,by decide⟩ := Fin.ext h8; subst n; constructor <;> rfl
  · have eq : n = ⟨9,by decide⟩ := Fin.ext h9; subst n; constructor <;> rfl
  · have eq : n = ⟨10,by decide⟩ := Fin.ext h10; subst n; constructor <;> rfl
  · have eq : n = ⟨11,by decide⟩ := Fin.ext h11; subst n; constructor <;> rfl
  · have eq : n = ⟨12,by decide⟩ := Fin.ext h12; subst n; constructor <;> rfl

theorem caller_save_granted {p : Placement} {initial current : Machine} {base : Address}
    (entry : Entry p initial base) (n : Fin 13)
    (sp : current.regs.get? .x2 = some (localStack initial).base) :
    CallerGranted p initial base (observe current (sitePC base (saveSite n)) (siteAt (saveSite n))) := by
  have shape := save_site_shape n
  apply caller_granted entry (saveSite n)
  · intro a width event
    simp [observe,shape.1] at event
  · intro a width event j hj
    simp [observe,shape.1,baseRegister,sp,shape.2] at event
    obtain ⟨rfl,rfl⟩ := event
    exact ⟨stack initial,by simp [writeRegions],(spill_slot entry n.val n.isLt).1 j hj⟩

def restoreSite (n : Fin 13) : SiteIndex := ⟨n.val + 63, by omega⟩
def restoreDestination (n : Fin 13) : regidx :=
  match (siteAt (restoreSite n)).scalar with
  | .LOAD (_,_,dst,_,_) => dst
  | _ => .Regidx 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem restore_site_shape (n : Fin 13) :
    (siteAt (restoreSite n)).scalar =
      .LOAD (BitVec.ofNat 12 (8*n.val),.Regidx 2,restoreDestination n,false,8) ∧
    (BitVec.ofNat 12 (8*n.val)).signExtend 64 = BitVec.ofNat 64 (8*n.val) := by
  have range : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 5 ∨ n.val = 6 ∨ n.val = 7 ∨ n.val = 8 ∨ n.val = 9 ∨ n.val = 10 ∨ n.val = 11 ∨ n.val = 12 := by have h := n.isLt; omega
  rcases range with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · have eq : n = ⟨0,by decide⟩ := Fin.ext h0; subst n; constructor <;> rfl
  · have eq : n = ⟨1,by decide⟩ := Fin.ext h1; subst n; constructor <;> rfl
  · have eq : n = ⟨2,by decide⟩ := Fin.ext h2; subst n; constructor <;> rfl
  · have eq : n = ⟨3,by decide⟩ := Fin.ext h3; subst n; constructor <;> rfl
  · have eq : n = ⟨4,by decide⟩ := Fin.ext h4; subst n; constructor <;> rfl
  · have eq : n = ⟨5,by decide⟩ := Fin.ext h5; subst n; constructor <;> rfl
  · have eq : n = ⟨6,by decide⟩ := Fin.ext h6; subst n; constructor <;> rfl
  · have eq : n = ⟨7,by decide⟩ := Fin.ext h7; subst n; constructor <;> rfl
  · have eq : n = ⟨8,by decide⟩ := Fin.ext h8; subst n; constructor <;> rfl
  · have eq : n = ⟨9,by decide⟩ := Fin.ext h9; subst n; constructor <;> rfl
  · have eq : n = ⟨10,by decide⟩ := Fin.ext h10; subst n; constructor <;> rfl
  · have eq : n = ⟨11,by decide⟩ := Fin.ext h11; subst n; constructor <;> rfl
  · have eq : n = ⟨12,by decide⟩ := Fin.ext h12; subst n; constructor <;> rfl

theorem caller_restore_granted {p : Placement} {initial current : Machine} {base : Address}
    (entry : Entry p initial base) (n : Fin 13)
    (sp : current.regs.get? .x2 = some (localStack initial).base) :
    CallerGranted p initial base (observe current (sitePC base (restoreSite n)) (siteAt (restoreSite n))) := by
  have shape := restore_site_shape n
  apply caller_granted entry (restoreSite n)
  · intro a width event j hj
    simp [observe,shape.1,baseRegister,sp,shape.2] at event
    obtain ⟨rfl,rfl⟩ := event
    exact ⟨stack initial,by simp [readRegions],(spill_slot entry n.val n.isLt).1 j hj⟩
  · intro a width event
    simp [observe,shape.1] at event

theorem caller_site_granted {p : Placement} {initial current : Machine} {base : Address}
    (entry : Entry p initial base) (i : SiteIndex)
    (sp : (1 ≤ i.val ∧ i.val < 14) ∨ (63 ≤ i.val ∧ i.val < 76) →
      current.regs.get? .x2 = some (localStack initial).base)
    (address : (i.val = 17 ∨ i.val = 45) → current.regs.get? .x18 = some (endpointAddress initial)) :
    CallerGranted p initial base (observe current (sitePC base i) (siteAt i)) := by
  by_cases data : dataSite i = true
  · have member := (data_sites i).1 data
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    by_cases family : i.val = 17
    · have addr := address (Or.inl family)
      have eq : i = (17 : SiteIndex) := Fin.ext family
      subst i
      exact caller_family_load_granted entry addr
    by_cases port : i.val = 45
    · have addr := address (Or.inr port)
      have eq : i = (45 : SiteIndex) := Fin.ext port
      subst i
      exact caller_port_load_granted entry addr
    by_cases save : i.val < 14
    · have lower : 1 ≤ i.val := by omega
      let n : Fin 13 := ⟨i.val-1,by omega⟩
      have eq : saveSite n = i := Fin.ext (by simp [saveSite,n]; omega)
      rw [←eq]
      exact caller_save_granted entry n (sp (by omega))
    · have lower : 63 ≤ i.val := by omega
      have upper : i.val < 76 := by omega
      let n : Fin 13 := ⟨i.val-63,by omega⟩
      have eq : restoreSite n = i := Fin.ext (by simp [restoreSite,n]; omega)
      rw [←eq]
      exact caller_restore_granted entry n (sp (by omega))
  · apply caller_granted_register_site entry i
    cases h : dataSite i <;> simp_all

end Discv5.SetEndpoint.RISCV64
