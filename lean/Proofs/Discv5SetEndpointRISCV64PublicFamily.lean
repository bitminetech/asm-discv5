import Proofs.Discv5SetEndpointRISCV64PublicStart

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false


def loadFamilyPublicTrace (p : Placement) (s : Machine) (base : Address) : List Event :=
  setupPublicTrace p s base ++
    [.caller (observation (put s .x18 (endpointAddress s)) base 17),.caller (observation s base 18)]

set_option linter.unusedSimpArgs false in
theorem load_family_public {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, Replay p base (link s) s (loadFamilyPublicTrace p s base) t ∧ Cursor p s base 19 t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x5 = some (family p s) ∧ t.regs.get? .x17 = some 4 ∧
      SavedPresent t ∧ t.mem = (spillMemory p s 13).mem := by
  obtain ⟨u,start,c,r9,r18,r22,present,memory⟩ := setup_arguments_public entry
  have reads : ∀ k < 8, Readable s base (endpointAddress s + (8#12).signExtend 64 + BitVec.ofNat 64 k) := by
    intro k hk
    apply endpoint_readable
    simpa using endpoint_span entry 8 8 (by decide) k hk
  have aligned : (endpointAddress s + (8#12).signExtend 64).toNat % 8 = 0 := by
    have valid := endpoint_valid entry
    change (endpointAddress s).toNat + 32 ≤ 2^64 at valid
    change (endpointAddress s + 8#64).toNat % 8 = 0
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (endpointAddress s).toNat + 8 < 2^64)]
    have h := entry.endpointAligned
    omega
  obtain ⟨load,cl⟩ := c.loadAt (j := (18 : SiteIndex)) entry .x18 .x5 (endpointAddress s) 8
    (by simpa [prepared,Gpr.read,read_put_other] using r18) reads aligned rfl rfl
  have same := endpoint_word_preserved entry c.frame 8 (by decide)
  obtain ⟨literal,ct⟩ := cl.addAt (j := (19 : SiteIndex)) entry .x17 .zero 0 4 rfl rfl rfl
  have eqLoad : observation u base 17 = observation (put s .x18 (endpointAddress s)) base 17 := by
    apply family_observation_public
    exact r18.trans (read_put s .x18 (endpointAddress s)).symm
  have eqLiteral (z : Machine) : observation z base 18 = observation s base 18 :=
    register_observation_public 18 rfl
  have run := (start.append load).append literal
  simp only [eqLoad,eqLiteral] at run
  refine ⟨_,?_,ct,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [loadFamilyPublicTrace,List.append_assoc,List.singleton_append] using run
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · exact (present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  exact memory


theorem load_family_public_trace_equal {p q : Placement} {s t : Machine} {base : Address}
    (stack : stackPointer s = stackPointer t) (endpoint : endpointAddress s = endpointAddress t) :
    loadFamilyPublicTrace p s base = loadFamilyPublicTrace q t base := by
  have a := setup_public_trace_equal (p := p) (q := q) (base := base) stack
  have b : observation (put s .x18 (endpointAddress s)) base 17 =
      observation (put t .x18 (endpointAddress t)) base 17 := by
    apply family_observation_public
    simp only [read_put,endpoint]
  have c : observation s base 18 = observation t base 18 := register_observation_public 18 rfl
  simp only [loadFamilyPublicTrace,a,b,c]

def familyPublicTrace (p : Placement) (s : Machine) (base : Address) : List Event :=
  loadFamilyPublicTrace p s base ++ [.caller (observation s base 19)]

theorem family_dispatch_public {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t, Replay p base (link s) s (familyPublicTrace p s base) t ∧
      (if family p s = 4#64 then Cursor p s base 20 t else Cursor p s base 32 t) ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x5 = some (family p s) ∧
      SavedPresent t ∧ t.mem = (spillMemory p s 13).mem := by
  obtain ⟨u,start,c,r9,r18,r22,r5,r17,present,memory⟩ := load_family_public entry
  by_cases family4 : family p s = 4#64
  · obtain ⟨branch,next⟩ := c.notEqualAt (j := (20 : SiteIndex)) entry .x5 .x17 (family p s) 4 false 42
      (by simpa [prepared,Gpr.read,read_put_other] using r5)
      (by simpa [prepared,Gpr.read,read_put_other] using r17) rfl (by simp [family4]) rfl
    have equalObs : observation u base 19 = observation s base 19 := register_observation_public 19 rfl
    have run := start.append branch
    rw [equalObs] at run
    refine ⟨jumpTo u (sitePC base 20),?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [familyPublicTrace] using run
    · simpa [family4] using next
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · exact (present.put .nextPC _).put .PC _
    exact memory
  · obtain ⟨branch,next⟩ := c.notEqualAt (j := (32 : SiteIndex)) entry .x5 .x17 (family p s) 4 true 42
      (by simpa [prepared,Gpr.read,read_put_other] using r5)
      (by simpa [prepared,Gpr.read,read_put_other] using r17) rfl (by simp [family4]) rfl
    have equalObs : observation u base 19 = observation s base 19 := register_observation_public 19 rfl
    have run := start.append branch
    rw [equalObs] at run
    refine ⟨jumpTo u (sitePC base 32),?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [familyPublicTrace] using run
    · simpa [family4] using next
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · simp [jumpTo,read_put_other,r9,r18,r22,r5,memory]
    · exact (present.put .nextPC _).put .PC _
    exact memory


theorem family_public_trace_equal {p q : Placement} {s t : Machine} {base : Address}
    (stack : stackPointer s = stackPointer t) (endpoint : endpointAddress s = endpointAddress t) :
    familyPublicTrace p s base = familyPublicTrace q t base := by
  have head := load_family_public_trace_equal (p := p) (q := q) (base := base) stack endpoint
  have tail : observation s base 19 = observation t base 19 := register_observation_public 19 rfl
  simp only [familyPublicTrace,head,tail]

end Discv5.SetEndpoint.RISCV64
