import Proofs.Discv5ShellCloseARM64MacOSNative
import Proofs.Discv5ShellNowARM64SystemEpilogue

namespace Discv5.ShellClose.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed)
open Discv5.ShellClose.MacOS (Completion)
open Discv5.ShellNow.ARM64.System (sitePC saved saveMem stack)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Bucket.ARM64 (offset_in read64_write64 read64_write64_disjoint)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 7000
set_option maxHeartbeats 2200000

def tailRegions (s : State) : List Region := [frame s, ⟨lazySlot s.pc,8⟩, ⟨context s,8⟩]

theorem tailWrite {s : State} {m n : Memory} {r : Region}
    (h : Writes [r] m n) (member : r ∈ tailRegions s) : Writes (tailRegions s) m n :=
  h.widen (by
    intro w hw a atByte
    simp only [List.mem_singleton] at hw
    subst w
    exact ⟨r, member, atByte⟩)

theorem tailLoaded {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} {m : Memory} (entry : Entry loader owned table s) (writes : Writes (tailRegions s) s.mem m) :
    Discv5.ShellNow.ARM64.System.Loaded words s.pc m := by
  have main := entry.stable ⟨s.pc,72⟩ (by simp [codeRegions])
  have lazy := entry.stable ⟨lazySlot s.pc,8⟩ (by simp [loaderData])
  have all := entry.distinct
  change List.Pairwise Region.Disjoint
    (⟨s.pc,72⟩ :: (codeRegions s.pc).tail ++ loaderData s.pc) at all
  have slots : (Region.mk s.pc 72).Disjoint ⟨lazySlot s.pc,8⟩ :=
    (List.pairwise_cons.mp all).1 _ (by simp [loaderData])
  refine loaded_after writes main.1 ?_ entry.main
  intro r member a inCode hit
  simp only [tailRegions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact main.2.1 a inCode (frameContains entry hit)
  · obtain ⟨i, small, rfl⟩ := hit
    exact slots _ inCode (offset_in lazy.1 small)
  · obtain ⟨i, small, rfl⟩ := hit
    exact main.2.2 _ inCode (offset_in entry.contextValid (by change i < 8 at small; change i < 64; omega))

theorem executeTail {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s u v : State} (entry : Entry loader owned table s)
    (writes : Writes (tailRegions s) s.mem u.mem) (site : Fin words.length)
    (pc : u.pc = sitePC s.pc site.val) (live : u.status = .Running)
    (effect : (program s.pc).evalInst instructions[site.val]! u = v) :
    Prefix s.pc (continuation s) loader regs c u [observe u instructions[site.val]!] v := by
  refine execute_at entry (tailLoaded entry writes) decoded site pc live ?_ effect
  have member : Region.mk s.pc 72 ∈ codeRegions s.pc := by simp [codeRegions]
  refine ⟨_, member, ?_⟩
  rw [pc]
  exact offset_in (entry.stable _ (List.mem_append_left _ member)).1
    (by change 4 * site.val < 72; have h : site.val < 18 := site.isLt; omega)

theorem return_state_pc {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : State} (entry : Entry loader owned table s) :
    (closeReturn regs c (atClose loader regs s)).pc = sitePC s.pc 10 :=
  atCloseLink entry

theorem return_state_sp (loader : Loader) (regs : Registers) (c : Completion) (s : State) :
    (closeReturn regs c (atClose loader regs s)).sp = saveBase s := by
  cases mode : loader.binding
  · simp only [closeReturn, atClose, mode]
    change (s.sp - 80#64) + 16#64 = s.sp - 64#64
    bv_omega
  · simp only [closeReturn, atClose, mode]
    rfl

theorem return_context (loader : Loader) (regs : Registers) (c : Completion) (s : State) :
    (closeReturn regs c (atClose loader regs s)).readReg64 (.gpr 19) = context s := by
  cases mode : loader.binding <;> simp only [atClose, mode] <;> rfl

private theorem boundMem (loader : Loader) (regs : Registers) (c : Completion) (s : State)
    (mode : loader.binding = .unresolved) :
    (closeReturn regs c (atClose loader regs s)).mem =
      (helperSaved loader s).mem.write64 (lazySlot s.pc) loader.closeAPI := by
  rw [show (closeReturn regs c (atClose loader regs s)).mem = (atClose loader regs s).mem from rfl]
  simp only [atClose, mode]
  change (atBinder loader s).mem.write64 (lazySlot s.pc) loader.closeAPI = _
  have same : (atBinder loader s).mem = (helperSaved loader s).mem := rfl
  rw [same]

theorem return_writes (loader : Loader) (regs : Registers) (c : Completion) (s : State) :
    Writes (tailRegions s) s.mem (closeReturn regs c (atClose loader regs s)).mem := by
  cases mode : loader.binding
  · rw [boundMem loader regs c s mode]
    exact (tailWrite (helperFrameWrites loader s) (by simp [tailRegions])).trans
      (tailWrite (write64_writes _ _ _) (by simp [tailRegions]))
  · have same : (closeReturn regs c (atClose loader regs s)).mem = (saved s 4).mem := by
      simp only [atClose, mode]
      rfl
    rw [same]
    exact tailWrite (savedWrites s 4 (by decide)) (by simp [tailRegions])

def SavedArea (s u : State) : Prop :=
  ∀ i < 64, u.mem.cells (saveBase s + BitVec.ofNat 64 i) = (saveMem s).cells (saveBase s + BitVec.ofNat 64 i)

theorem saveBase_mem (s : State) : (saved s 4).mem = saveMem s := rfl

private theorem saveAboveHelper (s : State) (off i : Nat) (hi : i < 64) :
    ¬ Within ((frame s).base + BitVec.ofNat 64 off) (16 - off) (saveBase s + BitVec.ofNat 64 i) := by
  rintro ⟨j, fit, same⟩
  have addr : (frame s).base + 16#64 = saveBase s := by
    change s.sp - 80#64 + 16#64 = s.sp - 64#64
    bv_omega
  rw [← addr, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add] at same
  rw [← BitVec.ofNat_add] at same
  have v := congrArg BitVec.toNat ((BitVec.add_right_inj (frame s).base).mp same)
  change (BitVec.ofNat 64 (16+i)).toNat = (BitVec.ofNat 64 (off+j)).toNat at v
  simp only [BitVec.toNat_ofNat] at v
  have l : 16 + i < 2^64 := by omega
  have r : off + j < 2^64 := by omega
  rw [Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt r] at v
  omega

theorem helperSaved_preserves (loader : Loader) (s : State) : SavedArea s (helperSaved loader s) := by
  intro i fit
  let u := cookieReady loader s
  have rwMem : (helperSaved loader s).mem =
      (u.mem.write64 (frame s).base (u.readReg64 (.gpr 16))).write64
        ((frame s).base + 8#64) (u.readReg64 (.gpr 17)) := rfl
  rw [rwMem, Discv5.Bucket.ARM64.write64_outside, Discv5.Bucket.ARM64.write64_outside]
  · rfl
  · intro written
    apply saveAboveHelper s 0 i fit
    obtain ⟨j, short, eq⟩ := written
    exact ⟨j, by omega, by simpa using eq⟩
  · exact saveAboveHelper s 8 i fit

theorem savedByte_inFrame {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (i : Nat) (fit : i < 64) :
    (frame s).Contains (saveBase s + BitVec.ofNat 64 i) := by
  apply frameContains entry
  have addr : (frame s).base + 16#64 = saveBase s := by
    change s.sp - 80#64 + 16#64 = s.sp - 64#64
    bv_omega
  refine ⟨16+i, by omega, ?_⟩
  rw [← addr, BitVec.ofNat_add, BitVec.add_assoc]

theorem return_saved {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : State} (entry : Entry loader owned table s) (regs : Registers) (c : Completion) :
    SavedArea s (closeReturn regs c (atClose loader regs s)) := by
  intro i fit
  cases mode : loader.binding
  · rw [boundMem loader regs c s mode, Discv5.Bucket.ARM64.write64_outside]
    · exact helperSaved_preserves loader s i fit
    · rintro ⟨j, small, eq⟩
      have region := entry.stable ⟨lazySlot s.pc,8⟩ (by simp [loaderData])
      apply region.2.1 _ _ (savedByte_inFrame entry i fit)
      rw [eq]
      exact offset_in region.1 small
  · rw [show (closeReturn regs c (atClose loader regs s)).mem = (saved s 4).mem from by
      simp only [atClose, mode]
      rfl, saveBase_mem]

end Discv5.ShellClose.ARM64.MacOS
