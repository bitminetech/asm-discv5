import Proofs.Discv5ShellReceiveARM64LinuxCommute

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

structure MemoryView (hidden : Address → Prop) (m n : Memory) : Prop where
  cells : ∀ a, ¬ hidden a → m.cells a = n.cells a
  permission : ∀ a, m.perm a = n.perm a

def PublicView (hidden : Address → Prop) (s t : State) : Prop :=
  s.setMem Memory.empty = t.setMem Memory.empty ∧ MemoryView hidden s.mem t.mem

def Visible (hidden : Address → Prop) (p : Address) (n : Nat) : Prop :=
  ∀ j < n, ¬ hidden (p + BitVec.ofNat 64 j)

theorem Visible.prefix {h p n k} (visible : Visible h p n) (fits : k ≤ n) :
    Visible h p k := fun j hi => visible j (Nat.lt_of_lt_of_le hi fits)

theorem Visible.suffix {h p n off k} (visible : Visible h p n) (fits : off + k ≤ n) :
    Visible h (p + BitVec.ofNat 64 off) k := by
  intro j hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact visible (off + j) (by omega)

theorem MemoryView.read8 {h m n} (same : MemoryView h m n) {p : Address} (visible : ¬ h p) :
    m.read8 p = n.read8 p := by simp only [Memory.read8, same.cells p visible]

theorem MemoryView.read16 {h m n} (same : MemoryView h m n) {p : Address} (visible : Visible h p 2) :
    m.read16 p = n.read16 p := by
  simp only [Memory.read16]
  rw [same.read8 (visible 0 (by decide)), same.read8 (visible 1 (by decide))]

theorem MemoryView.read32 {h m n} (same : MemoryView h m n) {p : Address} (visible : Visible h p 4) :
    m.read32 p = n.read32 p :=
  Discv5.ENREndpoint.ARM64.read32_same p (fun j hi => same.cells _ (visible j hi))

theorem MemoryView.read64 {h m n} (same : MemoryView h m n) {p : Address} (visible : Visible h p 8) :
    m.read64 p = n.read64 p :=
  Discv5.ENREndpoint.ARM64.read64_same p (fun j hi => same.cells _ (visible j hi))

theorem MemoryView.readSized {h m n} (same : MemoryView h m n) (p : Address)
    (sz : MemWidth) (signed : Bool) (visible : Visible h p sz.bytes) :
    m.readSized sz signed p = n.readSized sz signed p := by
  cases sz
  · have a : ¬ h p := by simpa only [BitVec.add_zero] using visible 0 (by decide)
    simp only [Memory.readSized, same.read8 a]
  · simp only [Memory.readSized, same.read16 visible]
  · simp only [Memory.readSized, same.read32 visible]
  · exact same.read64 visible

theorem MemoryView.allPerm {h m n} (same : MemoryView h m n) (f : Option Perm → Bool) (p : Address) (width : Nat) :
    m.allPerm f p width = n.allPerm f p width := by
  induction width generalizing p with
  | zero => rfl
  | succ k ih => simp only [Memory.allPerm, same.permission, ih]

theorem MemoryView.canRead {h m n} (same : MemoryView h m n) (p : Address) (width : Nat)
    (visible : Visible h p width) :
    m.canRead p width = n.canRead p width := by
  exact Discv5.ENREndpoint.ARM64.canRead_same _ _ (fun j hi => same.cells _ (visible j hi))

theorem MemoryView.fetch {h m n} (same : MemoryView h m n) (program : Program) {p : Address}
    (visible : Visible h p 4) :
    program.fetchMem m p = program.fetchMem n p := by
  have execute : m.canExec p 4 = n.canExec p 4 := same.allPerm (·.x) p 4
  simp only [Program.fetchMem, same.read32 visible, execute]

theorem MemoryView.write8 {h m n} (same : MemoryView h m n) (p : Address) (a b : BitVec 8)
    (payload : a = b ∨ h p) : MemoryView h (m.write8 p a) (n.write8 p b) := by
  refine ⟨?_, fun q => by simp only [Discv5.StoreBE.ARM64.write8_perm, same.permission]⟩
  intro q known
  by_cases pos : q = p
  · subst q
    have eq := payload.resolve_right known
    simp only [Memory.write8, if_true, eq, Memory.rawPerm, same.cells p known]
  · simp only [Memory.write8, if_neg pos, same.cells q known]

theorem MemoryView.write8_hidden {h m p} (hidden : h p) (b : BitVec 8) :
    MemoryView h (m.write8 p b) m := by
  refine ⟨?_, fun _ => Discv5.StoreBE.ARM64.write8_perm _ _ _ _⟩
  intro q shown
  have away : q ≠ p := fun eq => shown (eq.symm ▸ hidden)
  simp only [Memory.write8, if_neg away]

theorem MemoryView.trans {h m n k} (left : MemoryView h m n) (right : MemoryView h n k) :
    MemoryView h m k :=
  ⟨fun a ha => (left.cells a ha).trans (right.cells a ha),
    fun a => (left.permission a).trans (right.permission a)⟩

theorem MemoryView.symm {h m n} (same : MemoryView h m n) : MemoryView h n m :=
  ⟨fun a ha => (same.cells a ha).symm, fun a => (same.permission a).symm⟩

theorem MemoryView.write16 {h m n} (same : MemoryView h m n) (p : Address) (v : BitVec 16) :
    MemoryView h (m.write16 p v) (n.write16 p v) := by
  unfold Memory.write16
  exact (same.write8 _ _ _ (.inl rfl)).write8 _ _ _ (.inl rfl)

theorem MemoryView.write32 {h m n} (same : MemoryView h m n) (p : Address) (v : BitVec 32) :
    MemoryView h (m.write32 p v) (n.write32 p v) := by
  unfold Memory.write32
  iterate 4 (apply MemoryView.write8; rotate_left; exact .inl rfl)
  exact same

theorem MemoryView.write64 {h m n} (same : MemoryView h m n) (p : Address) (v : BitVec 64) :
    MemoryView h (m.write64 p v) (n.write64 p v) := by
  unfold Memory.write64
  iterate 8 (apply MemoryView.write8; rotate_left; exact .inl rfl)
  exact same

theorem MemoryView.writeSized {h m n} (same : MemoryView h m n) (p : Address) (sz : MemWidth) (v : Address) :
    MemoryView h (m.writeSized sz p v) (n.writeSized sz p v) := by
  cases sz
  · exact same.write8 _ _ _ (.inl rfl)
  · exact same.write16 _ _
  · exact same.write32 _ _
  · exact same.write64 _ _

theorem PublicView.replace {h : Address → Prop} {s t : State} (same : PublicView h s t) :
    t = s.setMem t.mem := by
  have eq := congrArg (fun u : State => u.setMem t.mem) same.1
  exact eq.symm

theorem PublicView.pc {h : Address → Prop} {s t : State} (same : PublicView h s t) : s.pc = t.pc := by
  have eq := congrArg State.pc same.1
  exact eq

theorem PublicView.sp {h : Address → Prop} {s t : State} (same : PublicView h s t) : s.sp = t.sp := by
  have eq := congrArg State.sp same.1
  exact eq

theorem PublicView.link {h : Address → Prop} {s t : State} (same : PublicView h s t) :
    continuation s = continuation t := by
  have eq := congrArg continuation same.1
  exact eq

theorem read_visible {owner s p n} (e : Entry table socket deadline owner) (loan : ReadLoan owner s p n) :
    Visible (eventStorage owner).Contains p n := by
  intro j hi hidden
  obtain ⟨r, member, inside⟩ := loan.1 j hi
  simp [readableRegions] at member
  rcases member with rfl | rfl | rfl
  · exact e.outputApart _ inside hidden
  · exact e.immutable _ (by simp) _ (by simp [writableRegions]) _ inside hidden
  · exact e.immutable _ (by simp) _ (by simp [writableRegions]) _ inside hidden

theorem exec_visible {owner} (e : Entry table socket deadline owner) {r : Region}
    (member : r ∈ executableRegions owner) {off n} (fits : off + n ≤ r.size) :
    Visible (eventStorage owner).Contains (r.base + BitVec.ofNat 64 off) n := by
  intro j hi hidden
  exact e.immutable r (by simp [member]) _ (by simp [writableRegions]) _
    (offset_span (e.regions r (by simp [member])) fits j hi) hidden

end Discv5.ShellReceive.ARM64.Linux
