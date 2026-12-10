import Proofs.Discv5SetEndpointRISCV64CountedStart

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option linter.unusedSimpArgs false in
theorem load_family_count {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay p base (link s) s trace t ∧ trace.length = 19 ∧ (∀ e ∈ trace, EventGranted p s base e) ∧ Cursor p s base 19 t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x5 = some (family p s) ∧ t.regs.get? .x17 = some 4 ∧
      SavedPresent t ∧ t.mem = (spillMemory p s 13).mem := by
  obtain ⟨trace,u,start,count,grants,c,r9,r18,r22,present,memory⟩ := setup_arguments_count entry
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
  refine ⟨_,_,(start.append load).append literal,?_,?_,ct,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [List.length_append,count]
  · intro e member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with (old | rfl) | rfl
    · exact grants e old
    · exact caller_family_load_granted entry r18
    · exact caller_granted_register_site entry 18 rfl
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · exact (present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  exact memory


end Discv5.SetEndpoint.RISCV64
