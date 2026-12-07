import Proofs.Discv5ENREndpointX86_64
import Requirements.Discv5ENREndpointX86_64

namespace Discv5.ENREndpoint.X86_64

open X86 Discv5.Baseline

theorem region_offset (r : Region) (valid : r.Valid) (i : Nat) (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at valid
  have bound : i < 2^64 := by omega
  have total : r.base.toNat + i < 2^64 := by omega
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt total]
  omega

theorem input_valid {g : Grants} {s : Cpu} (entry : Entry g s) : (input s).Valid := by
  have fits : (source s).toNat + 128 ≤ 2^64 := entry.inputValid
  change (source s + 80#64).toNat + 48 ≤ 2^64
  rw [BitVec.toNat_add]
  change ((source s).toNat + 80) % 2^64 + 48 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem writeN_frame (m : Mem) (p a v : Val) (n : Nat)
    (away : ∀ j < n, a ≠ p + BitVec.ofNat 64 j) :
    (m.writeN p v n).read a = m.read a := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    have head : a ≠ p := by simpa using away 0 (by omega)
    have tail (j : Nat) (inside : j < n) : a ≠ p + 1#64 + BitVec.ofNat 64 j := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact away (1+j) (by omega)
    exact (ih _ _ _ tail).trans (Mem.read_write_ne _ _ _ _ head)

theorem outputSpan {g : Grants} {s : Cpu} (entry : Entry g s) {off n : Nat}
    (fits : off + n ≤ 32) (j : Nat) (inside : j < n) :
    (output s).Contains (destination s + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_offset (output s) entry.outputValid _ (by change off + j < 32; omega)

theorem inputSpan {g : Grants} {s : Cpu} (entry : Entry g s) {off n : Nat}
    (near : 80 ≤ off) (fits : off + n ≤ 128) (j : Nat) (inside : j < n) :
    (input s).Contains (source s + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    show off + j = 80 + (off - 80 + j) by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact region_offset (input s) (input_valid entry) _ (by change off - 80 + j < 48; omega)

def Frame (s : Cpu) (m : Mem) : Prop :=
  ∀ a, ¬(output s).Contains a → m.read a = s.mem.read a

theorem Frame.refl (s : Cpu) : Frame s s.mem := fun _ _ => rfl

theorem Frame.store {g : Grants} {s : Cpu} {m : Mem} (entry : Entry g s)
    (frame : Frame s m) {off n : Nat} (fits : off + n ≤ 32) (v : Val) :
    Frame s (m.writeN (destination s + BitVec.ofNat 64 off) v n) := by
  intro a outside
  have apart (j : Nat) (inside : j < n) : a ≠ destination s + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
    intro eq
    exact outside (eq.symm ▸ outputSpan entry fits j inside)
  exact (writeN_frame m _ a v n apart).trans (frame a outside)

theorem Frame.image {g : Grants} {s : Cpu} {m : Mem}
    (entry : Entry g s) (frame : Frame s m) : ImageLoaded s.rip m := by
  unfold ImageLoaded memoryImage
  have loaded : memoryImage s.rip s.mem = Image.x86_64 := entry.loaded
  refine Eq.trans ?_ loaded
  unfold memoryImage
  apply List.map_congr_left
  intro i listed
  rw [frame]
  exact entry.separateCode _ (region_offset (code s) entry.codeValid i (List.mem_range.mp listed))

theorem readN_congr {m m' : Mem} (p : Val) (n : Nat)
    (same : ∀ i < n, m.read (p + BitVec.ofNat 64 i) = m'.read (p + BitVec.ofNat 64 i)) :
    m.readN p n = m'.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have head : m.read p = m'.read p := by simpa using same 0 (by omega)
    have tail (i : Nat) (inside : i < n) :
        m.read (p + 1#64 + BitVec.ofNat 64 i) = m'.read (p + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + i) (by omega)
    simp only [Mem.readN, head]
    exact congrArg (fun v : Val => (v <<< 8) ||| (m'.read p).setWidth 64) (ih _ tail)

theorem Frame.load {g : Grants} {s : Cpu} {m : Mem} (entry : Entry g s)
    (frame : Frame s m) {off n : Nat} (near : 80 ≤ off) (fits : off + n ≤ 128) :
    m.readN (source s + BitVec.ofNat 64 off) n =
      s.mem.readN (source s + BitVec.ofNat 64 off) n := by
  apply readN_congr
  intro i inside
  exact frame _ (entry.separateInput _ (inputSpan entry near fits i inside))

theorem Frame.returnSlot {g : Grants} {s : Cpu} {m : Mem}
    (entry : Entry g s) (frame : Frame s m) :
    m.readSize .q s.regs.rsp = continuation s := by
  unfold Mem.readSize continuation
  apply readN_congr
  intro i inside
  exact frame _ (entry.separateStack _ (region_offset (stack s) entry.stackValid i inside))

end Discv5.ENREndpoint.X86_64
