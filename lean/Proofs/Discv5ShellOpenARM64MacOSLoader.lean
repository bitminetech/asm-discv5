import Proofs.Discv5ShellOpenARM64MacOSScratch
import Proofs.Discv5ShellReceiveMacOSArm64Stub

namespace Discv5.ShellOpen.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.MacOS
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ENREndpoint.ARM64 (read64_same read32_same allPerm_same)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable [host : Host] {ep : UDPEndpoint} {owner s t u : State} {c : Environment} {op : Operation}

theorem LoaderRun.append {n k trace more} (left : LoaderRun owner n s trace t)
    (right : LoaderRun owner k t more u) :
    LoaderRun owner (k + n) s (trace ++ more) u := by
  induction left with
  | done => exact right
  | next i live away code fetch shape loan step _ ih =>
    exact .next i live away code fetch shape loan step (ih right)

theorem loaderStep {base : Address} {ws : List (BitVec 32)} {instr : Instr} {len : Nat}
    (e : Entry ep owner) (fr : Frame owner s)
    (region : Region.mk base len ∈ executableRegions owner)
    (loaded : Loaded ws base owner.mem) (j : Nat) (fit : j < ws.length)
    (span : 4*j + 4 ≤ len) (enc : decode ws[j] = some instr)
    (pc : s.pc = sitePC base j) (running : s.status = .Running)
    (loan : LoaderLoan owner s instr)
    (step : (userProgram owner.pc).evalInst instr s = t) (shape : LoaderInstruction instr := by constructor) :
    LoaderRun owner 1 s [.user (loaderAccess s instr)] t := by
  have valid := e.regions _ (List.mem_append_left _ (List.mem_append_left _ region))
  have inside (i : Nat) (hi : i < 4) :
      (Region.mk base len).Contains (s.pc + BitVec.ofNat 64 i) := by
    rw [pc]
    exact offset_span valid (off := 4*j) span i hi
  have same (i : Nat) (hi : i < 4) :
      s.mem.cells (s.pc + BitVec.ofNat 64 i) = owner.mem.cells (s.pc + BitVec.ofNat 64 i) :=
    frame_immutable e fr (List.mem_append_left _ region) (inside i hi)
  refine .next instr running ?_ (fun i hi => ⟨_,region,inside i hi⟩) ?_ shape loan step (.done _)
  · intro wrong
    apply e.returnOutside _ region
    rw [← wrong]
    simpa only [BitVec.add_zero] using inside 0 (by decide)
  · obtain ⟨align, exec, word⟩ := loaded ⟨j, fit⟩
    have aligned : s.pc.toNat % 4 = 0 := pc ▸ align
    have executable : s.mem.canExec s.pc 4 = true :=
      (allPerm_same _ _ _ same).trans (by rw [pc]; exact exec)
    have data : s.mem.read32 s.pc = ws[j] :=
      (read32_same _ same).trans (by rw [pc]; exact word)
    have absent : (userProgram owner.pc).externAt? s.pc = none := rfl
    simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
      aligned, ne_self_iff_false, executable, Bool.not_true, data, enc]

theorem readRegion (e : Entry ep owner) (fr : Frame owner s) {r : Region}
    (member : r ∈ readableRegions owner) : ReadLoan owner s r.base r.size :=
  ⟨fun i hi => ⟨r, member, offset_in (e.regions _ (by simp [member])) hi⟩, fr.2.2 _ _ (e.reads _ member)⟩

theorem systemRegion (e : Entry ep owner) (fr : Frame owner s) {r : Region}
    (member : r ∈ systemWrites owner) : SystemLoan owner s r.base r.size := by
  have grant : r ∈ writableRegions owner := List.mem_append_right _ member
  refine ⟨fun i hi => ⟨r, member, offset_in (e.regions _ (by simp [grant])) hi⟩, ?_⟩
  simpa only [BitVec.add_zero] using write_permission fr (e.writes _ grant)
    (off := 0) (width := r.size) (by omega)

theorem protectedRead (e : Entry ep owner) (fr : Frame owner s) {r : Region}
    (member : r ∈ protectedData owner) :
    ∀ j < r.size, s.mem.cells (r.base + BitVec.ofNat 64 j) =
      owner.mem.cells (r.base + BitVec.ofNat 64 j) := by
  have read : r ∈ readableRegions owner := by simp [readableRegions, member]
  intro j fit
  apply fr.1
  rintro ⟨w, granted, hit⟩
  exact e.dataApart _ member w granted _ (offset_in (e.regions _ (by simp [read])) fit) hit

theorem slide_page (e : Entry ep owner) (p : Address) :
    page (slide owner.pc p) = slide owner.pc (page p) := by
  have aligned : (owner.pc - linkBase .pinned) &&& 0xfff#64 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (owner.pc - linkBase .pinned).toNat &&& (2^12 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact e.slideAligned
  have shift (q : Address) : slide owner.pc q = q + (owner.pc - linkBase .pinned) := by
    rw [slide, BitVec.sub_eq_add_neg, ← BitVec.add_assoc, BitVec.add_comm owner.pc,
      BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rw [shift, shift (page p)]
  exact Discv5.ShellReceive.MacOS.ARM64.slide_page _ _ aligned

omit host in
theorem slide_add (base addr delta : Address) :
    slide base addr + delta = slide base (addr + delta) := by
  rw [slide, slide, BitVec.add_assoc, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm (-linkBase .pinned), ← BitVec.add_assoc addr, BitVec.sub_eq_add_neg]

end Discv5.ShellOpen.ARM64.MacOS
