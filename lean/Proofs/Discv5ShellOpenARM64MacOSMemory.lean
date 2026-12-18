import Proofs.Discv5ShellOpenARM64MacOSGuide
import Proofs.Discv5BucketARM64Saved
import Proofs.Discv5ENREndpointARM64Memory
import Proofs.Discv5NodeRemoveARM64Memory
import Proofs.Discv5CopyARM64Memory

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline

variable [host : Host]
open Discv5.Bucket.ARM64 (offset_in write64_outside write64_bytes)
open Discv5.Copy.ARM64 (canRead_split writeBytes_perm)
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same)

omit host in
theorem offset_span {r : Region} (valid : r.Valid) {off width : Nat} (fits : off + width ≤ r.size) :
    ∀ j < width, r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  intro j inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in valid (by omega)

omit host in
theorem word_readable (m : Memory) (address value a : Address) (n : Nat)
    (read : m.canRead a n = true) : (m.write64 address value).canRead a n = true := by
  rw [write64_bytes]
  generalize Discv5.Bucket.ARM64.wordBytes value = bytes
  induction bytes generalizing m address with
  | nil => exact read
  | cons byte rest ih =>
    exact ih _ _ (Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ read)

theorem frame_write {s t : State} (stable : Frame s t) (address value : Address)
    (owned : ∀ i < 8, Writable s (address + BitVec.ofNat 64 i)) :
    Frame s (t.setMem (t.mem.write64 address value)) := by
  refine ⟨?_, fun a => ?_, fun a n permission => ?_⟩
  · intro a away
    change (t.mem.write64 address value).cells a = s.mem.cells a
    rw [write64_outside _ _ _ _ (by
      rintro ⟨i, within, rfl⟩
      exact away (owned i within))]
    exact stable.1 _ away
  · change (t.mem.write64 address value).perm a = s.mem.perm a
    rw [write64_bytes, writeBytes_perm, stable.2.1]
  · exact word_readable _ _ _ _ _ (stable.2.2 a n permission)

theorem write_permission {s t : State} (stable : Frame s t)
    {r : Region} (grant : s.mem.canWrite r.base r.size = true) {off width : Nat} (fits : off + width ≤ r.size) :
    t.mem.canWrite (r.base + BitVec.ofNat 64 off) width = true := by
  have same (p : Option Perm → Bool) (a : Address) (n : Nat) :
      t.mem.allPerm p a n = s.mem.allPerm p a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm, stable.2.1, ih]
  unfold Memory.canWrite at grant ⊢
  rw [same]
  have split : r.size = off + (width + (r.size - off - width)) := by omega
  rw [split, Discv5.Zero.ARM64.allPerm_split (p := off)] at grant
  have remain := (Bool.and_eq_true_iff.mp grant).2
  rw [Discv5.Zero.ARM64.allPerm_split (p := width)] at remain
  exact (Bool.and_eq_true_iff.mp remain).1

theorem read_permission {s t : State} (stable : Frame s t)
    {r : Region} (grant : s.mem.canRead r.base r.size = true) {off width : Nat} (fits : off + width ≤ r.size) :
    t.mem.canRead (r.base + BitVec.ofNat 64 off) width = true := by
  apply stable.2.2
  have split : r.size = off + (width + (r.size - off - width)) := by omega
  rw [split, canRead_split (p := off)] at grant
  have remain := (Bool.and_eq_true_iff.mp grant).2
  rw [canRead_split (p := width)] at remain
  exact (Bool.and_eq_true_iff.mp remain).1

theorem read_loan {ep s t} (e : Entry ep s)
    (stable : Frame s t) {r : Region} (granted : r ∈ readableRegions s)
    {off width : Nat} (fits : off + width ≤ r.size) :
    ReadLoan s t (r.base + BitVec.ofNat 64 off) width := by
  refine ⟨fun j inside => ⟨r, granted, ?_⟩, read_permission stable (e.reads r granted) fits⟩
  exact offset_span (e.regions r (by simp [granted])) fits j inside

theorem write_loan {ep s t} (e : Entry ep s)
    (stable : Frame s t) {r : Region} (granted : r ∈ callerWrites s)
    {off width : Nat} (fits : off + width ≤ r.size) :
    WriteLoan s t (r.base + BitVec.ofNat 64 off) width := by
  refine ⟨fun j inside => ⟨r, granted, ?_⟩, write_permission stable (e.writes r (List.mem_append_left _ granted)) fits⟩
  exact offset_span (e.regions r (by simp [writableRegions, granted])) fits j inside

theorem frame_immutable {ep s t} (e : Entry ep s)
    (stable : Frame s t) {r : Region} (stableRegion : r ∈ executableRegions s ++ [input s])
    {a : Address} (inside : r.Contains a) :
    t.mem.cells a = s.mem.cells a := by
  apply stable.1
  rintro ⟨w, granted, written⟩
  exact e.immutable r stableRegion w granted a inside written

theorem code_at {ep s t} (e : Entry ep s)
    (stable : Frame s t) : ImageLoaded s.pc t.mem := by
  intro i
  obtain ⟨aligned, exec, word⟩ := e.wrapper i
  have region : (code s).Valid := e.regions _ (by simp [executableRegions])
  have inside (j : Nat) (fits : j < 4) : (code s).Contains (pcAt s.pc i + BitVec.ofNat 64 j) := by
    apply offset_span region (off := i.val * 4) (width := 4) ?_ j fits
    change i.val * 4 + 4 ≤ 320
    have h := i.isLt
    omega
  have same (j : Nat) (fits : j < 4) :
      t.mem.cells (pcAt s.pc i + BitVec.ofNat 64 j) = s.mem.cells (pcAt s.pc i + BitVec.ofNat 64 j) :=
    frame_immutable e stable (by simp [executableRegions]) (inside j fits)
  exact ⟨aligned, (allPerm_same _ _ _ same).trans exec, (read32_same _ same).trans word⟩

theorem fetches {ep s u} (e : Entry ep s)
    (stable : Frame s u) {i : Slot} {instr : Instr} (position : u.pc = pcAt s.pc i)
    (running : u.status = .Running) (ins : decoded i = some instr) :
    Fetches s.pc u i instr := by
  refine ⟨running, position, ins, ?_⟩
  rw [position]
  exact (fetch_word (code_at e stable) i).trans ins

theorem caller_live {ep} {s u : State} (e : Entry ep s)
    {i : Slot} (position : u.pc = pcAt s.pc i) :
    u.pc ≠ continuation s := by
  intro atReturn
  apply e.returnOutside (code s) (by simp [executableRegions])
  rw [← atReturn, position]
  apply offset_in (e.regions _ (by simp [executableRegions]))
  change i.val * 4 < 320
  have := i.isLt
  omega

theorem retire {ep s u v} {c : Discv5.ShellOpen.ARM64.MacOS.Environment} (e : Entry ep s)
    (stable : Frame s u) {i : Slot} {instr : Instr} (position : u.pc = pcAt s.pc i)
    (running : u.status = .Running) (ins : decoded i = some instr)
    (userInstruction : instr ≠ .system false 0) (stepped : (userProgram s.pc).evalInst instr u = v)
    (loan : UserLoan s u instr := by trivial)
    (located : Located (layout s) u instr := by first | rfl | trivial)
    (progress : v.pc = targetPC (layout s) c.replies i u.pc instr := by rfl) :
    Guided s c u [observe i instr u] [] v :=
  .ordinary i instr (fetches e stable position running ins) (caller_live e position) userInstruction loan located progress stepped (.done _)


omit host in
theorem bytes_readable (m : Memory) (addr a : Address)
    (bytes : List (BitVec 8)) (n : Nat) (grant : m.canRead a n = true) :
    (m.writeBytes addr bytes).canRead a n = true := by
  induction bytes generalizing m addr with
  | nil => exact grant
  | cons value rest ih =>
    exact ih _ _ (Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ grant)

theorem frame_bytes {s t : State} (stable : Frame s t) (address : Address) (bytes : List (BitVec 8))
    (owned : ∀ i < bytes.length, Writable s (address + BitVec.ofNat 64 i)) :
    Frame s (t.setMem (t.mem.writeBytes address bytes)) := by
  refine ⟨?_, fun a => ?_, fun a n grant => ?_⟩
  · intro a outside
    change (t.mem.writeBytes address bytes).cells a = s.mem.cells a
    rw [Discv5.Copy.ARM64.writeBytes_outside _ _ _ _ (by
      rintro ⟨i, within, rfl⟩
      exact outside (owned i within))]
    exact stable.1 _ outside
  · change (t.mem.writeBytes address bytes).perm a = s.mem.perm a
    rw [writeBytes_perm, stable.2.1]
  · exact bytes_readable _ _ _ _ _ (stable.2.2 a n grant)

theorem frame_write32 {s t : State} (stable : Frame s t) (address : Address) (value : BitVec 32)
    (owned : ∀ i < 4, Writable s (address + BitVec.ofNat 64 i)) :
    Frame s (t.setMem (t.mem.write32 address value)) := by
  rw [Discv5.ENREndpoint.ARM64.write32_bytes]
  exact frame_bytes stable address _ owned

theorem frame_same_memory {s t u : State} (same : t.mem = u.mem) (fr : Frame s t) : Frame s u := by
  unfold Frame at *
  rw [← same]
  exact fr

end Discv5.ShellOpen.ARM64.MacOS
