import Proofs.Discv5SetEndpointRISCV64Start
import Proofs.Discv5SetEndpointRISCV64Data

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

theorem endpoint_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (endpointRegion s).Valid := entry.readValid _ (by simp [readRegions])

theorem endpoint_span {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (off width : Nat) (fits : off + width ≤ 32) :
    Span (endpointRegion s) (endpointAddress s + BitVec.ofNat 64 off) width := by
  exact region_span (endpoint_valid entry) fits

theorem endpoint_readable {s : Machine} {base a : Address} (inside : (endpointRegion s).Contains a) :
    Readable s base a := ⟨endpointRegion s,by simp [readRegions],inside⟩

theorem endpoint_not_writable {p : Placement} {s : Machine} {base a : Address}
    (entry : Entry p s base) (inside : (endpointRegion s).Contains a) : ¬Writable s a := by
  rintro ⟨region,member,owned⟩
  simp only [writeRegions,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact entry.stackApart (endpointRegion s) (by simp) a owned inside
  · exact entry.tableApart (endpointRegion s) (by simp) a owned inside

theorem endpoint_byte_preserved {p : Placement} {s t : Machine} {base a : Address}
    (entry : Entry p s base) (frame : Frame p s t) (inside : (endpointRegion s).Contains a) :
    (view p t).byteAt a = (view p s).byteAt a :=
  frame.inputByte entry (endpoint_readable inside) (endpoint_not_writable entry inside)

theorem mappedBytes_congr_at {m n : LinuxMapping} (a : Address) (width : Nat)
    (same : ∀ j < width, m.byteAt (a + BitVec.ofNat 64 j) = n.byteAt (a + BitVec.ofNat 64 j)) :
    mappedBytes m a width = mappedBytes n a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have first : m.byteAt a = n.byteAt a := by
      simpa only [BitVec.add_zero] using same 0 (by omega)
    cases width with
    | zero => exact first
    | succ width =>
      have rest := ih (a + 1#64) (fun j hj => by
        rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (1 + j) from address_offset a 1 j]
        exact same (1 + j) (by omega))
      change (mappedBytes m (a + 1#64) (width + 1) ++ m.byteAt a) =
        (mappedBytes n (a + 1#64) (width + 1) ++ n.byteAt a)
      rw [rest, first]

theorem endpoint_word_preserved {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) (off : Nat) (fits : off + 8 ≤ 32) :
    mappedBytes (view p t) (endpointAddress s + BitVec.ofNat 64 off) 8 =
      mappedBytes (view p s) (endpointAddress s + BitVec.ofNat 64 off) 8 := by
  apply mappedBytes_congr_at
  intro i hi
  exact endpoint_byte_preserved entry frame (endpoint_span entry off 8 fits i hi)

set_option linter.unusedSimpArgs false in
theorem load_family {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay p base (link s) s trace t ∧ Cursor p s base 19 t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (endpointAddress s) ∧
      t.regs.get? .x22 = some 0 ∧ t.regs.get? .x5 = some (family p s) ∧ t.regs.get? .x17 = some 4 ∧
      SavedPresent t ∧ t.mem = (spillMemory p s 13).mem := by
  obtain ⟨trace,u,start,c,r9,r18,r22,present,memory⟩ := setup_arguments entry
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
  refine ⟨_,_,(start.append load).append literal,ct,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put, family, ← same, r9,r18,r22]
  · exact (present.writeAdvance _ _ _ _ _).writeAdvance _ _ _ _ _
  exact memory

end Discv5.SetEndpoint.RISCV64
