import Models.Discv5ShellSendARM64Windows
import Proofs.Discv5NodeRemoveARM64Memory
import Proofs.Discv5BucketARM64Saved
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in write64_outside write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_perm canRead_split)
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same)

set_option maxRecDepth 4000

def MemoryFrame (s t : State) : Prop :=
  (∀ a, ¬writable s a → t.mem.cells a = s.mem.cells a) ∧
  (∀ a, t.mem.perm a = s.mem.perm a) ∧
  ∀ a n, s.mem.canRead a n = true → t.mem.canRead a n = true

theorem offset_span {r : Region} (valid : r.Valid) {off width : Nat} (fits : off + width ≤ r.size) :
    ∀ j < width, r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  intro j inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in valid (by omega)

theorem word_readable (m : Memory) (address value a : Address) (n : Nat)
    (read : m.canRead a n = true) : (m.write64 address value).canRead a n = true := by
  rw [write64_bytes]
  generalize Discv5.Bucket.ARM64.wordBytes value = bytes
  induction bytes generalizing m address with
  | nil => exact read
  | cons byte rest ih =>
    exact ih _ _ (Discv5.Model.NodeRemove.ARM64.write8_canRead _ _ _ _ _ read)

theorem MemoryFrame.same {s t : State} (same : t.mem = s.mem) : MemoryFrame s t := by
  rw [MemoryFrame, same]
  exact ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ h => h⟩

theorem frame_write {s t : State} (stable : MemoryFrame s t) (address value : Address)
    (owned : ∀ i < 8, writable s (address + BitVec.ofNat 64 i)) :
    MemoryFrame s (t.setMem (t.mem.write64 address value)) := by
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

theorem write_permission {s t : State} (stable : MemoryFrame s t)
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

theorem read_permission {s t : State} (stable : MemoryFrame s t)
    {r : Region} (grant : s.mem.canRead r.base r.size = true) {off width : Nat} (fits : off + width ≤ r.size) :
    t.mem.canRead (r.base + BitVec.ofNat 64 off) width = true := by
  apply stable.2.2
  have split : r.size = off + (width + (r.size - off - width)) := by omega
  rw [split, canRead_split (p := off)] at grant
  have remain := (Bool.and_eq_true_iff.mp grant).2
  rw [canRead_split (p := width)] at remain
  exact (Bool.and_eq_true_iff.mp remain).1

theorem code_byte {sendAPI errorAPI table socket act s t} (e : Entry sendAPI errorAPI table socket act s) (f : MemoryFrame s t)
    (a : Address) (codeInside : (code s).Contains a ∨ (childCode s).Contains a) :
    t.mem.cells a = s.mem.cells a := by
  apply f.1
  rintro (stack | event)
  · rcases codeInside with found | found
    · exact (e.writesApart (frame s) (by simp)).1 _ found stack
    · exact (e.writesApart (frame s) (by simp)).2.1 _ found stack
  · rcases codeInside with found | found
    · exact (e.writesApart (eventStorage s) (by simp)).1 _ found event
    · exact (e.writesApart (eventStorage s) (by simp)).2.1 _ found event

theorem code_at {sendAPI errorAPI table socket act s t} (e : Entry sendAPI errorAPI table socket act s) (f : MemoryFrame s t) :
    ImageLoaded s.pc t.mem := by
  intro i
  obtain ⟨aligned, exec, word⟩ := e.image i
  have stable (j : Nat) (fit : j < 4) :
      t.mem.cells (sitePC s.pc i.val + BitVec.ofNat 64 j) =
        s.mem.cells (sitePC s.pc i.val + BitVec.ofNat 64 j) := by
    apply code_byte e f _ ∘ Or.inl
    exact offset_span e.codeValid (off := 4 * i.val) (width := 4)
      (by change 4 * i.val + 4 ≤ 172; have := i.isLt; omega) j fit
  exact ⟨aligned, (allPerm_same _ _ _ stable).trans exec, (read32_same _ stable).trans word⟩

theorem fetch_at {base : Address} {m : Memory} (loaded : ImageLoaded base m) (i : Site) :
    (program base).fetchMem m (sitePC base i.val) = some instructions[i.val]! := by
  obtain ⟨aligned, exec, code⟩ := loaded i
  have decodeOne : ∀ i : Site, decode words[i.val]! = some instructions[i.val]! := by decide +kernel
  have absent : (program base).externAt? (sitePC base i.val) = none := rfl
  simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, exec, Bool.not_true, code, decodeOne i]

theorem retire {sendAPI errorAPI table socket act s u v} (e : Entry sendAPI errorAPI table socket act s)
    (env : Environment) (phase : ErrorState) (i : Site)
    (stable : MemoryFrame s u) (live : u.status = .Running) (pos : u.pc = sitePC s.pc i.val)
    (exec : (program s.pc).evalInst instructions[i.val]! u = v) :
    Replay env s.pc (continuation s) sendAPI errorAPI phase u
      [.ordinary (Discv5.ShellSockaddr.ARM64.observe instructions[i.val]! u)] [] phase v := by
  have away : u.pc ≠ continuation s := by
    intro same
    apply e.returnOutside.1
    rw [← same, pos]
    apply offset_in e.codeValid
    change 4 * i.val < 172
    have := i.isLt
    omega
  have found : (program s.pc).fetchMem u.mem u.pc = some instructions[i.val]! := by
    rw [pos]
    exact fetch_at (code_at e stable) i
  refine Replay.step i live away pos found ?_
  rw [exec]
  exact .done phase v

theorem Replay.append {env base stop sendAPI errorAPI first middle final s t u xs ys sent next}
    (left : Replay env base stop sendAPI errorAPI first s xs sent middle t)
    (right : Replay env base stop sendAPI errorAPI middle t ys next final u) :
    Replay env base stop sendAPI errorAPI first s (xs ++ ys) (sent ++ next) final u := by
  induction left with
  | done => exact right
  | step i running away pos fetch _ ih => exact .step i running away pos fetch (ih right)
  | thunk name i running away pos fetch _ ih => exact .thunk name i running away pos fetch (ih right)
  | child pc away completed _ ih =>
    rw [List.append_assoc]
    exact .child pc away completed (ih right)
  | send running away pos lr allowed _ ih => exact .send running away pos lr allowed (ih right)
  | getError running away pos lr _ ih => exact .getError running away pos lr (ih right)

end Discv5.ShellSend.ARM64.Windows
