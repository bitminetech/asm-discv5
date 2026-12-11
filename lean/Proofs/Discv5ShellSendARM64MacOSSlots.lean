import Proofs.Discv5ShellSendARM64MacOSResolve
import Proofs.Discv5ShellSendARM64MacOSSend

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (write64_outside offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 6500

theorem eventOutside {loader table socket act s} (entry : Entry loader table socket act s)
    (site off : Nat) (value : Address) (t : State) (fits : off + 8 ≤ 24) {p : Address}
    (away : ¬(eventStorage s).Contains p) : (eventAt s site off value t).mem.cells p = t.mem.cells p := by
  unfold eventAt Discv5.ShellSockaddr.ARM64.memoryAt
  apply write64_outside
  rintro ⟨i, hi, rfl⟩
  exact away (offset_span (entry.validData (eventStorage s) (by simp)) fits i hi)

theorem preambleOutside {loader table socket act s} (entry : Entry loader table socket act s)
    {p : Address} (away : ¬writable s p) : (pBranch s).mem.cells p = s.mem.cells p := by
  have stack : ¬(frame s).Contains p := fun h => away (.inl h)
  have ev : ¬(eventStorage s).Contains p := fun h => away (.inr h)
  change (p13 s).mem.cells p = _
  calc
    (p13 s).mem.cells p = (p12 s).mem.cells p := eventOutside entry 13 16 0 _ (by decide) ev
    _ = (p10 s).mem.cells p := eventOutside entry 12 8 7 (p11 s) (by decide) ev
    _ = (p5 s).mem.cells p := eventOutside entry 10 0 24 (p9 s) (by decide) ev
    _ = s.mem.cells p := stack_prefix_outside entry
      (bytes := Discv5.Bucket.ARM64.savedBytes s 4) (by rw [Discv5.Bucket.ARM64.saved_length]; decide) stack

theorem afterChildOutside {loader table socket dest payload s t trace}
    (entry : Entry loader table socket (.send dest payload) s)
    (done : Discv5.ShellSockaddr.ARM64.Completed .macos (childBase s.pc) (childReturn s.pc) (atChild s) trace t)
    {p : Address} (away : ¬writable s p) : t.mem.cells p = s.mem.cells p := by
  have safety := (ARM64.MacOS.discv5_shell_sockaddr.equal.memorySafety _ _ _ (childEntry entry) done).2
  have childAway : ¬Discv5.ShellSockaddr.ARM64.Within (Discv5.ShellSockaddr.ARM64.output (atChild s)) 32 p := by
    rintro ⟨i, hi, rfl⟩
    apply away ∘ Or.inl
    exact offset_span (entry.validData (frame s) (by simp)) (off := 64) (width := 32)
      (by change 96 ≤ 192; decide) i hi
  exact (safety.1 _ childAway).trans (preambleOutside entry away)

theorem slotMember (s : State) (name : Import) : Region.mk (lazySlot s.pc name) 8 ∈ loaderData s.pc := by
  cases name <;> simp [loaderData]

theorem initialSlot {loader table socket dest payload s t trace}
    (entry : Entry loader table socket (.send dest payload) s)
    (done : Discv5.ShellSockaddr.ARM64.Completed .macos (childBase s.pc) (childReturn s.pc) (atChild s) trace t)
    (name : Import) : t.mem.read64 (lazySlot s.pc name) = importTarget loader s.pc name := by
  let r : Region := ⟨lazySlot s.pc name, 8⟩
  have member : r ∈ executableRegions s ++ loaderData s.pc ++ [context s, actionStorage s (.send dest payload)] :=
    List.mem_append_left _ (List.mem_append_right _ (slotMember s name))
  have valid := entry.valid r (List.mem_append_left _ (List.mem_append_right _ (slotMember s name)))
  have same : t.mem.read64 r.base = s.mem.read64 r.base := by
    apply read64_same
    intro i hi
    have here : r.Contains (r.base + BitVec.ofNat 64 i) := offset_in valid hi
    apply afterChildOutside entry done
    rintro (frame | event)
    · exact entry.disjointWrites _ (by simp) r member _ here frame
    · exact entry.disjointWrites _ (by simp) r member _ here event
  exact same.trans (entry.slotBound name)

end Discv5.ShellSend.ARM64.MacOS
