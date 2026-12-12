import ImportedProofs.Discv5ChallengeNew.X86_64.Entry

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Reseed.X86_64 (read_word_congr)

def Frame (s : Cpu) (m : Mem) : Prop :=
  ∀ p, ¬Written s p → m.read p = s.mem.read p

theorem Frame.refl (s : Cpu) : Frame s s.mem := fun _ _ => rfl

theorem written_exclusive {s : Cpu} {sha p : Val} (written : Written s p) :
    (scope s sha).exclusive p := by
  obtain ⟨r, member, inside⟩ := written
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact ⟨_, by simp, inside⟩
  · refine ⟨slotLoan s, by simp, ?_⟩
    change (challenge s).toNat ≤ p.toNat ∧ p.toNat < (challenge s).toNat + 135 at inside
    change (challenge s).toNat ≤ p.toNat ∧ p.toNat < (challenge s).toNat + 136
    omega
  · exact ⟨_, by simp, inside⟩

theorem Frame.shared {s : Cpu} {m : Mem} {sha d authority}
    (entry : Entry s sha d authority) (frame : Frame s m)
    {p : Val} (loan : (scope s sha).shared p) : m.read p = s.mem.read p :=
  frame p (fun change => entry.separated p (written_exclusive change) loan)

theorem shared_code {s : Cpu} {sha p : Val} {r : Region}
    (member : r ∈ codeRegions s sha) (inside : r.Contains p) : (scope s sha).shared p :=
  ⟨r, by simp [member], inside⟩

theorem shared_data {s : Cpu} {sha p : Val} {r : Region}
    (member : r ∈ dataRegions s) (inside : r.Contains p) : (scope s sha).shared p :=
  ⟨r, by simp [member], inside⟩

theorem Frame.readData {s : Cpu} {m : Mem} {sha d authority}
    (entry : Entry s sha d authority) (frame : Frame s m)
    {r : Region} (member : r ∈ dataRegions s) {i : Nat} (inside : i < r.bytes) :
    m.read (r.base + BitVec.ofNat 64 i) = s.mem.read (r.base + BitVec.ofNat 64 i) :=
  frame.shared entry (shared_data member
    (caller_region_contains_offset r (entry.dataValid r member) i inside))

theorem Frame.returnWord {s : Cpu} {m : Mem} {sha d authority}
    (entry : Entry s sha d authority) (frame : Frame s m) :
    m.readSize .q s.regs.rsp = continuation s := by
  apply read_word_congr
  intro i within
  exact frame.readData entry (r := returnBytes s) (by simp [dataRegions]) within

theorem Frame.rootWord {s : Cpu} {m : Mem} {sha d authority}
    (entry : Entry s sha d authority) (frame : Frame s m) :
    m.readSize .q (rootAddress s) = root s := by
  apply read_word_congr
  intro i within
  exact frame.readData entry (r := rootBytes s) (by simp [dataRegions]) within

theorem Frame.clockWord {s : Cpu} {m : Mem} {sha d authority}
    (entry : Entry s sha d authority) (frame : Frame s m) :
    m.readSize .q (clockAddress s) = s.mem.readSize .q (clockAddress s) := by
  apply read_word_congr
  intro i within
  exact frame.readData entry (r := clockBytes s) (by simp [dataRegions]) within

theorem Frame.wrapperLoaded {s : Cpu} {m : Mem} {sha d authority}
    (entry : Entry s sha d authority) (frame : Frame s m) : imageLoaded s.rip m := by
  intro i within
  have member : (⟨s.rip, extent⟩ : Region) ∈ codeRegions s sha := by simp [codeRegions]
  have inside := caller_region_contains_offset _ (entry.codeValid _ member) i within
  exact (frame.shared entry (shared_code member inside)).trans (entry.wrapper i within)

theorem stack_valid {s : Cpu} {sha d authority} (entry : Entry s sha d authority) :
    (stackBytes s).Valid := by
  have h := s.regs.rsp.isLt
  have floor := entry.frameAvailable
  change (s.regs.rsp - 728#64).toNat + 728 ≤ 2^64
  rw [BitVec.toNat_sub_of_le (show (728#64).toNat ≤ s.regs.rsp.toNat from floor)]
  simp only [show (728#64).toNat = 728 by rfl] at *
  omega

theorem call_slot_valid {s : Cpu} {sha d authority} (entry : Entry s sha d authority) :
    (⟨s.regs.rsp - 64#64, 8⟩ : Region).Valid := by
  have h := s.regs.rsp.isLt
  have floor := entry.frameAvailable
  change (s.regs.rsp - 64#64).toNat + 8 ≤ 2^64
  rw [BitVec.toNat_sub_of_le (show (64#64).toNat ≤ s.regs.rsp.toNat from by change 64 ≤ s.regs.rsp.toNat; omega)]
  simp only [show (64#64).toNat = 64 by rfl] at *
  omega

theorem call_slot_within {s : Cpu} {sha d authority} (entry : Entry s sha d authority)
    {p : Val} (inside : (⟨s.regs.rsp - 64#64, 8⟩ : Region).Contains p) :
    (stackBytes s).Contains p := by
  have floor := entry.frameAvailable
  change (s.regs.rsp - 64#64).toNat ≤ p.toNat ∧
    p.toNat < (s.regs.rsp - 64#64).toNat + 8 at inside
  change (s.regs.rsp - 728#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 728#64).toNat + 728
  rw [BitVec.toNat_sub_of_le (show (64#64).toNat ≤ s.regs.rsp.toNat from by change 64 ≤ s.regs.rsp.toNat; omega)] at inside
  rw [BitVec.toNat_sub_of_le (show (728#64).toNat ≤ s.regs.rsp.toNat from floor)]
  simp only [show (728#64).toNat = 728 by rfl, show (64#64).toNat = 64 by rfl] at *
  omega

def part (r : Region) (offset length : Nat) : Region :=
  ⟨r.base + BitVec.ofNat 64 offset, length⟩

theorem part_base {r : Region} (valid : r.Valid) {off : Nat} (fit : off < r.bytes) :
    (r.base + BitVec.ofNat 64 off).toNat = r.base.toNat + off := by
  change r.base.toNat + r.bytes ≤ 2^64 at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + off < 2^64)]

theorem part_valid {r : Region} {offset length : Nat}
    (valid : r.Valid) (offsetFit : offset < r.bytes) (fit : offset + length ≤ r.bytes) :
    (part r offset length).Valid := by
  change r.base.toNat + r.bytes ≤ 2^64 at valid
  change (r.base + BitVec.ofNat 64 offset).toNat + length ≤ 2^64
  rw [part_base valid offsetFit]
  omega

theorem part_contained {r : Region} {offset length : Nat} {p : Val}
    (valid : r.Valid) (offsetFit : offset < r.bytes) (fit : offset + length ≤ r.bytes)
    (inside : (part r offset length).Contains p) : r.Contains p := by
  change (r.base + BitVec.ofNat 64 offset).toNat ≤ p.toNat ∧
    p.toNat < (r.base + BitVec.ofNat 64 offset).toNat + length at inside
  rw [part_base valid offsetFit] at inside
  change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.bytes
  omega

theorem written_slot_valid {s : Cpu} {sha d authority} (entry : Entry s sha d authority) :
    (writtenSlot s).Valid := by
  have wide := entry.slotValid
  change (challenge s).toNat + 136 ≤ 2^64 at wide
  change (challenge s).toNat + 135 ≤ 2^64
  omega

theorem slot_part_written {s : Cpu} {sha d authority} (entry : Entry s sha d authority)
    {offset length : Nat} {p : Val} (nonempty : 0 < length)
    (fit : offset + length ≤ 135) (inside : (part (writtenSlot s) offset length).Contains p) :
    Written s p := by
  refine ⟨writtenSlot s, by simp, ?_⟩
  exact part_contained (written_slot_valid entry) (by change offset < 135; omega) fit inside

theorem frame_part_written {s : Cpu} {sha d authority} (entry : Entry s sha d authority)
    {offset length : Nat} {p : Val} (nonempty : 0 < length)
    (fit : offset + length ≤ 728) (inside : (part (stackBytes s) offset length).Contains p) :
    Written s p := by
  refine ⟨stackBytes s, by simp, ?_⟩
  exact part_contained (stack_valid entry) (by change offset < 728; omega) fit inside

theorem child_call_continuation {s : Cpu} {sha d authority} (entry : Entry s sha d authority)
    {off : Nat} (fit : off < extent) :
    (scope s sha).shared (s.rip + BitVec.ofNat 64 off) ∧
      authority.executable (s.rip + BitVec.ofNat 64 off) := by
  have member : (⟨s.rip, extent⟩ : Region) ∈ codeRegions s sha := by simp [codeRegions]
  have inside := caller_region_contains_offset _ (entry.codeValid _ member) off fit
  exact ⟨shared_code member inside, entry.executable _ ⟨_, member, inside⟩⟩

end Discv5.ChallengeNew.X86_64
