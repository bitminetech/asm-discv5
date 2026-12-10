import Proofs.Discv5ShellCloseARM64MacOSReplay
import Proofs.Discv5NodeRemoveARM64Memory

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.Bucket.ARM64 (offset_in write64_bytes write64_outside)
open Discv5.Copy.ARM64 (writeBytes_perm canRead_split)
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same)
open Discv5.Zero.ARM64 (allPerm_split)

def Writes (regions : List Region) (m n : Memory) : Prop :=
  (∀ a, (∀ r ∈ regions, ¬ Within r.base r.size a) → n.cells a = m.cells a) ∧
  (∀ a, n.perm a = m.perm a) ∧
  (∀ a width, m.canRead a width = true → n.canRead a width = true)

theorem Writes.refl (m : Memory) (regions : List Region) : Writes regions m m :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ h => h⟩

theorem Writes.trans {regions : List Region} {m n p : Memory} (a : Writes regions m n)
    (b : Writes regions n p) : Writes regions m p :=
  ⟨fun addr no => (b.1 addr no).trans (a.1 addr no), fun addr => (b.2.1 addr).trans (a.2.1 addr),
    fun addr width h => b.2.2 addr width (a.2.2 addr width h)⟩

theorem Writes.widen {m n : Memory} {small big : List Region}
    (moves : Writes small m n)
    (within : ∀ r ∈ small, ∀ a, Within r.base r.size a → ∃ w ∈ big, Within w.base w.size a) :
    Writes big m n := by
  refine ⟨?_, moves.2⟩
  intro a away
  apply moves.1 a
  intro r member hit
  obtain ⟨w, wide, taken⟩ := within r member a hit
  exact away w wide taken

theorem write64_writes (m : Memory) (address value : Address) :
    Writes [⟨address, 8⟩] m (m.write64 address value) := by
  refine ⟨fun a outside => write64_outside m address a value (outside ⟨address,8⟩ (by simp)), ?_, ?_⟩
  · intro a
    rw [write64_bytes, writeBytes_perm]
  · intro a width read
    rw [write64_bytes]
    generalize Discv5.Bucket.ARM64.wordBytes value = bytes
    induction bytes generalizing m address with
    | nil => exact read
    | cons byte rest ih =>
      exact ih _ _ (Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ read)

theorem inside_frame {s : State} {off width : Nat} (fit : off + width ≤ 80) {a : Address}
    (inside : Within ((frame s).base + BitVec.ofNat 64 off) width a) :
    Within (frame s).base 80 a := by
  rcases inside with ⟨i, lt, atByte⟩
  refine ⟨off + i, by omega, ?_⟩
  simpa only [BitVec.ofNat_add, BitVec.add_assoc] using atByte

theorem writeStack_writes (s : State) (m : Memory) (off : Nat) (value : Address) (fit : off + 8 ≤ 80) :
    Writes [frame s] m (m.write64 ((frame s).base + BitVec.ofNat 64 off) value) :=
  (write64_writes m _ _).widen (by
    intro r member a covered
    simp only [List.mem_singleton] at member
    subst r
    exact ⟨frame s, by simp, inside_frame fit covered⟩)

theorem permissions_unchanged {m n : Memory} (same : ∀ a, n.perm a = m.perm a)
    (perm : Option Perm → Bool) (base : Address) (nbytes : Nat) :
    n.allPerm perm base nbytes = m.allPerm perm base nbytes := by
  induction nbytes generalizing base with
  | zero => rfl
  | succ count ih => simp only [Memory.allPerm, same base, ih]

theorem permitted_slice {m n : Memory} (same : ∀ a, n.perm a = m.perm a)
    (perm : Option Perm → Bool) (base : Address) {total off width : Nat} (fit : off + width ≤ total)
    (permission : m.allPerm perm base total = true) :
    n.allPerm perm (base + BitVec.ofNat 64 off) width = true := by
  rw [permissions_unchanged same]
  rw [show total = off + (width + (total - (off + width))) by omega,
    allPerm_split, allPerm_split] at permission
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp permission).2).1

theorem stackWritable {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} {m : Memory} (entry : Entry loader owned table s)
    (perm : ∀ a, m.perm a = s.mem.perm a) {off width : Nat} (fit : off + width ≤ 80) :
    m.canWrite ((frame s).base + BitVec.ofNat 64 off) width = true :=
  permitted_slice perm _ _ fit entry.stackWrite

theorem stackReadable {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} {m : Memory} (entry : Entry loader owned table s)
    (preserve : ∀ a width, s.mem.canRead a width = true → m.canRead a width = true)
    {off width : Nat} (fit : off + width ≤ 80) :
    m.canRead ((frame s).base + BitVec.ofNat 64 off) width = true := by
  have grant := entry.stackRead
  rw [show 80 = off + (width + (80 - (off + width))) by omega, canRead_split, canRead_split] at grant
  exact preserve _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp grant).2).1

/-- An instruction write inside its permitted region cannot invalidate any
disjoint fetched instruction, including the linker-generated thunk. -/
theorem loaded_after {m n : Memory} {regions : List Region} {words : List (BitVec 32)} {base : Address}
    (written : Writes regions m n)
    (valid : (Region.mk base (4 * words.length)).Valid)
    (disjoint : ∀ r ∈ regions, ∀ a, (Region.mk base (4 * words.length)).Contains a → ¬ Within r.base r.size a)
    (load : Loaded words base m) : Loaded words base n := by
  intro site
  obtain ⟨aligned, exec, raw⟩ := load site
  have stable (i : Nat) (fits : i < 4) :
      n.cells (sitePC base site.val + BitVec.ofNat 64 i) =
        m.cells (sitePC base site.val + BitVec.ofNat 64 i) := by
    apply written.1
    intro r member covered
    refine disjoint r member _ ?_ covered
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in valid (by change 4 * site.val + i < 4 * words.length; have := site.isLt; omega)
  exact ⟨aligned, (allPerm_same _ _ _ stable).trans exec, (read32_same _ stable).trans raw⟩

theorem frameValid {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) : (frame s).Valid := by
  change (s.sp - 80#64).toNat + 80 ≤ 2^64
  rw [BitVec.toNat_sub_of_le entry.stackRoom]
  change s.sp.toNat - 80 + 80 ≤ 2^64
  have top := s.sp.isLt
  have lower := entry.stackRoom
  omega

theorem frameContains {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) {a : Address}
    (hit : Within (frame s).base 80 a) : (frame s).Contains a := by
  obtain ⟨i, fit, eq⟩ := hit
  rw [eq]
  exact offset_in (frameValid entry) fit

theorem mainLoaded {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} {m : Memory} (entry : Entry loader owned table s) (writes : Writes [frame s] s.mem m) :
    Loaded words s.pc m := by
  have stable := entry.stable ⟨s.pc,72⟩ (by simp [codeRegions])
  refine loaded_after writes stable.1 ?_ entry.main
  intro w member a code stack
  simp only [List.mem_singleton] at member
  subst w
  exact stable.2.1 a code (frameContains entry stack)

theorem executeMain {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Discv5.ShellClose.MacOS.Completion} {s u v : State}
    (entry : Entry loader owned table s) (writes : Writes [frame s] s.mem u.mem)
    (site : Fin words.length) (pc : u.pc = sitePC s.pc site.val) (live : u.status = .Running)
    (step : (program s.pc).evalInst instructions[site.val]! u = v) :
    Prefix s.pc (continuation s) loader regs c u [observe u instructions[site.val]!] v := by
  refine execute_at entry (mainLoaded entry writes) decoded site pc live ?_ step
  have member : Region.mk s.pc 72 ∈ codeRegions s.pc := by simp [codeRegions]
  refine ⟨⟨s.pc,72⟩, member, ?_⟩
  rw [pc]
  exact offset_in ((entry.stable _ (List.mem_append_left _ member)).1)
    (by have h : site.val < 18 := site.isLt; change 4 * site.val < 72; omega)

end Discv5.ShellClose.ARM64.MacOS
