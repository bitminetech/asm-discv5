import Proofs.Discv5EntrySetARM64Call
import Proofs.Discv5CopyARM64Replay

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read32_agrees write_bytes_preserves_read)
open Discv5.Zero.ARM64 (Within)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm writeBytes_perm)

structure DataFrame (s : State) (m : Memory) : Prop where
  outside : ∀ a, ¬ (stack s).Contains a → ¬ (table s).Contains a → m.cells a = s.mem.cells a
  perms : ∀ a, m.perm a = s.mem.perm a
  reads : ∀ r ∈ readRegions s, m.canRead r.base r.size = true
  stackWrite : m.canWrite (stack s).base (stack s).size = true
  tableWrite : m.canWrite (table s).base (table s).size = true

theorem DataFrame.initial {s : State} (entry : Entry s) : DataFrame s s.mem :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, entry.readGrant,
    entry.writeGrant _ (by simp [writeRegions]), entry.writeGrant _ (by simp [writeRegions])⟩

theorem DataFrame.write {s : State} {m : Memory} (frame : DataFrame s m) (base : Address)
    (bytes : List (BitVec 8))
    (authorized : ∀ a, Within base bytes.length a → (stack s).Contains a ∨ (table s).Contains a) :
    DataFrame s (m.writeBytes base bytes) := by
  refine ⟨?_, fun a => (writeBytes_perm m base a bytes).trans (frame.perms a), ?_, ?_, ?_⟩
  · intro a offStack offTable
    exact (writeBytes_outside _ _ _ _ (fun hit => (authorized a hit).elim offStack offTable)).trans
      (frame.outside a offStack offTable)
  · intro r member
    exact write_bytes_preserves_read _ _ _ _ _ (frame.reads r member)
  · unfold Memory.canWrite
    rw [writeBytes_allPerm]
    exact frame.stackWrite
  · unfold Memory.canWrite
    rw [writeBytes_allPerm]
    exact frame.tableWrite

theorem DataFrame.executable {s : State} {m : Memory} (frame : DataFrame s m) (a : Address) (n : Nat) :
    m.canExec a n = s.mem.canExec a n := by
  unfold Memory.canExec
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, frame.perms, ih]

theorem DataFrame.code_word {s : State} {m : Memory} (entry : Entry s) (frame : DataFrame s m)
    {r : Region} (member : r ∈ textRegions s) {off : Nat} (fit : off + 4 ≤ r.size) :
    m.read32 (r.base + BitVec.ofNat 64 off) = s.mem.read32 (r.base + BitVec.ofNat 64 off) := by
  apply read32_agrees
  intro j hi
  have codeValid := entry.codeValid r member
  have codeByte : r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in codeValid (by omega)
  have codeCase : r = code s ∨ r = copyCode s := by simpa [textRegions] using member
  have stackDisjoint := entry.stackApart r (by rcases codeCase with rfl | rfl <;> simp)
  have tableDisjoint := entry.tableApart r (by rcases codeCase with rfl | rfl <;> simp)
  exact frame.outside _ (fun hit => stackDisjoint _ hit codeByte) (fun hit => tableDisjoint _ hit codeByte)

theorem DataFrame.caller_image {s : State} {m : Memory} (entry : Entry s) (frame : DataFrame s m) :
    ImageLoaded s.pc m := by
  intro i
  obtain ⟨align, exec, bytes⟩ := entry.callerImage i
  have fit : 4 * i.val + 4 ≤ (code s).size := by
    change 4 * i.val + 4 ≤ 324
    have := i.isLt
    omega
  exact ⟨align, (frame.executable _ _).trans exec,
    (frame.code_word entry (by simp [textRegions]) fit).trans bytes⟩

theorem DataFrame.child_image {s : State} {m : Memory} (entry : Entry s) (frame : DataFrame s m) :
    Discv5.Copy.ARM64.ImageLoaded (copyPC s.pc) m := by
  intro i
  obtain ⟨align, exec, bytes⟩ := entry.copyImage i
  have fit : 4 * i.val + 4 ≤ (copyCode s).size := by
    change 4 * i.val + 4 ≤ 48
    have := i.isLt
    omega
  exact ⟨align, (frame.executable _ _).trans exec,
    (frame.code_word entry (by simp [textRegions]) fit).trans bytes⟩

theorem DataFrame.copy_authority {s u : State} (entry : Entry s) (frame : DataFrame s u.mem)
    (live : u.status = .Running) (aligned : u.sp.toNat % 16 = 0) :
    CopyAuthority s u :=
  ⟨frame.caller_image entry, frame.child_image entry, live, aligned, frame.reads, frame.tableWrite⟩

/-- Replaying the verified child also identifies the full native write operation.
The registered child theorem's uniqueness links this characterization to the
same final state and event sequence used by the checked call. -/
theorem child_exact {s t : State} {trace : List Discv5.Copy.ARM64.Observation}
    (copy : CheckedCopy) (entry : Discv5.Copy.ARM64.Entry s)
    (run : Discv5.Copy.ARM64.Completed s t trace) :
    t.mem = s.mem.writeBytes (Discv5.Copy.ARM64.destination s)
      (Discv5.Copy.ARM64.readBytes s.mem (Discv5.Copy.ARM64.source s) (Discv5.Copy.ARM64.size s)) := by
  obtain ⟨original, events, actual, _, _, _, unique, _⟩ := copy.termination s entry
  obtain ⟨canonical, replay, returned, kept, mem, _⟩ :=
    Discv5.Copy.ARM64.wholeCall entry.cursor rfl
  have live := Discv5.Copy.ARM64.kept_status kept
  have complete : Discv5.Copy.ARM64.Completed s canonical _ :=
    ⟨replay, returned, live.trans entry.cursor.live.running⟩
  have sameRun := (unique t trace run).1
  have sameProof := (unique _ _ complete).1
  have same : t = canonical := sameRun.trans sameProof.symm
  exact same ▸ mem

end Discv5.EntrySet.ARM64
