import Proofs.Discv5PacketEncodeRISCV64Restore

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement stackPointer savedGpr saved_put advance advanceData put_replace)
open Discv5.NodeFind.RISCV64 (executeScalar)
open Discv5.SetEndpoint.RISCV64 (assignGPR_run)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

variable {linked : LinkedImage}

private theorem return_link {p : Placement} {initial start s : Machine} {base : Address}
    (post : RestoreEntry linked p initial start base) (frame : Frame p start s) (mem : s.mem = start.mem)
    (atPC : s.regs.get? .PC = some (base + 532#64)) (ra : s.regs.get? .x1 = some (link initial)) :
    BodyReplay linked base (link initial) s [(s,siteAt linked 175)] (advance s (link initial)) := by
  let next := put s .nextPC (base + 534#64)
  have nextFrame := frame.put .nextPC (base + 534#64) rfl
  have profile := post.ready next nextFrame.stable mem
  have aligned := halfword_aligned_of_toNat _ post.linkAligned
  have native := run_link_return next (link initial) (base + 534#64)
    ((read_put_other _ _ _ _ (by decide)).trans ra) (read_put _ _ _) aligned profile.compressed profile.landingPads
  have effect : (executeScalar (siteAt linked 175).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt linked 175).offset + BitVec.ofNat 64 (siteAt linked 175).encoding.width)) =
      .ok (.Retire_Success ()) (put s .nextPC (link initial)) := by
    change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run (put s .nextPC (base + 532#64 + 2#64)) = _
    have fall : base + 532#64 + 2#64 = base + 534#64 := by rw [BitVec.add_assoc]; rfl
    rw [fall]
    simpa only [next, put_replace] using native
  exact retire_at (post.ready s frame.stable mem) 175 atPC effect (read_put _ _ _)

private theorem saved_temporary {s : Machine} (val : Address) (i : Nat) :
    savedGpr (put s .x5 val) i = savedGpr s i := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    exact read_put_other _ _ _ _ (by decide)
  | _ + 13 => rfl

def releaseHigh (s : Machine) (base : Address) :=
  advanceData s (base+526#64) .x5 4096#64
def releaseAmount (s : Machine) (base : Address) :=
  advanceData (releaseHigh s base) (base+530#64) .x5 2464#64
def release (initial s : Machine) (base : Address) :=
  advanceData (releaseAmount s base) (base+532#64) .x2 (stackPointer initial)

def releaseTrace (linked : LinkedImage) (initial s : Machine) (base : Address) :=
  [(s,siteAt linked 172),(releaseHigh s base,siteAt linked 173),(releaseAmount s base,siteAt linked 174),
   (release initial s base,siteAt linked 175)]

theorem release_keeps (initial s : Machine) (base : Address) (i : Nat) :
    savedGpr (release initial s base) i = savedGpr s i := by
  simp only [release,releaseAmount,releaseHigh,advanceData,saved_temporary,saved_put .PC _ _ (.inl rfl),
    saved_put .x2 _ _ (.inr (.inr rfl)),saved_put .nextPC _ _ (.inr (.inl rfl))]

theorem release_path {p : Placement} {initial start s : Machine} {base : Address}
    (post : RestoreEntry linked p initial start base) (frame : Frame p start s) (mem : s.mem = start.mem)
    (pc : s.regs.get? .PC = some (base+524#64))
    (sp : s.regs.get? .x2 = some (stack initial).base)
    (linkReg : s.regs.get? .x1 = some (link initial)) :
    let u := advance (release initial s base) (link initial)
    BodyReplay linked base (link initial) s (releaseTrace linked initial s base) u ∧
    Frame p start u := by
  let a := releaseHigh s base
  let b := releaseAmount s base
  let c := release initial s base
  have fa : Frame p start a := advance_frame frame _ .x5 _ rfl
  have fb : Frame p start b := advance_frame fa _ .x5 _ rfl
  have fc : Frame p start c := advance_frame fb _ .x2 _ rfl
  have first : BodyReplay linked base (link initial) s [(s,siteAt linked 172)] a := by
    let pre := put s .nextPC (base+526#64)
    have run : (executeScalar (siteAt linked 172).scalar).run
        (put s .nextPC (sitePC linked base 172 + BitVec.ofNat 64 (siteAt linked 172).encoding.width)) =
        .ok (.Retire_Success ()) (put pre .x5 4096#64) := by
      change (execute_UTYPE 1 (.Regidx 5) .LUI).run (put s .nextPC (base+524#64+2#64)) = _
      rw [BitVec.add_assoc]
      simp only [execute_UTYPE,run_bind,run_pure,assignGPR_run,RETIRE_SUCCESS]
      rfl
    have next : (put pre .x5 4096#64).regs.get? .nextPC = some (base+526#64) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    exact retire_at (post.ready s frame.stable mem) 172 pc run next
  have second : BodyReplay linked base (link initial) a [(a,siteAt linked 173)] b := by
    have arg : a.regs.get? .x5 = some 4096#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := add_register_immediate (post.ready a fa.stable mem) 173 (read_put _ _ _)
      (.Regidx 5) (.Regidx 5) (-1632) 4096#64 rfl arg
    rw [registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have third : BodyReplay linked base (link initial) b [(b,siteAt linked 174)] c := by
    have ptr : b.regs.get? .x2 = some (stack initial).base := by
      simp [b,releaseAmount,releaseHigh,advanceData,read_put_other,sp]
    have arg : b.regs.get? .x5 = some 2464#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    have run := add_registers (post.ready b fb.stable mem) 174 (read_put _ _ _) (.Regidx 5)
      (.Regidx 2) (.Regidx 2) (stack initial).base 2464#64 rfl ptr arg
    have eq : (stack initial).base + 2464#64 = stackPointer initial := BitVec.sub_add_cancel _ _
    rw [eq,registerStep,fallPC,sitePC,BitVec.add_assoc] at run
    exact run
  have ra : c.regs.get? .x1 = some (link initial) :=
    (release_keeps initial s base 0).trans linkReg
  have last := return_link post fc mem (read_put _ _ _) ra
  exact ⟨first.append (second.append (third.append last)),(fc.put .nextPC _ rfl).put .PC _ rfl⟩

def exitTrace (linked : LinkedImage) (initial s : Machine) (base : Address) :=
  restoreTrace linked initial s base 13 (by decide) ++
    releaseTrace linked initial (restored initial s base 13) base

theorem finish {p : Placement} {initial s : Machine} {base : Address}
    (entry : SaveEntry linked p initial base (link initial)) (post : RestoreEntry linked p initial s base)
    (pc : s.regs.get? .PC = some (base+498#64)) (sp : s.regs.get? .x2 = some (stack initial).base) :
    ∃ t, t = advance (release initial (restored initial s base 13) base) (link initial) ∧
      BodyReplay linked base (link initial) s (exitTrace linked initial s base) t ∧ Frame p s t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) := by
  let u := restored initial s base 13
  let v := release initial u base
  have run := restore_path entry post pc sp 13 (by decide)
  have frame : Frame p s u := restored_frame initial s base 13
  have same : u.mem = s.mem := restored_mem initial s base 13
  have next : u.regs.get? .PC = some (base+524#64) := restored_pc pc 13
  have ptr : u.regs.get? .x2 = some (stack initial).base :=
    (restored_keep initial s base 13 .x2 (.inl rfl)).trans sp
  have saved (i : Nat) (fit : i < 13) : savedGpr u i = savedGpr initial i :=
    restored_saved (start := s) entry 13 i (by decide) fit
  have ra : u.regs.get? .x1 = some (link initial) := (saved 0 (by decide)).trans post.linkReg
  obtain ⟨last,kept⟩ := release_path post frame same next ptr ra
  refine ⟨advance v (link initial),rfl,run.append last,kept,same,read_put _ _ _,?_,?_,?_⟩
  · have ok : u.regs.get? .x10 = s.regs.get? .x10 := restored_keep initial s base 13 .x10 (.inr rfl)
    simp [v,advance,release,releaseAmount,releaseHigh,advanceData,read_put_other,ok]
  · simp [v,advance,release,advanceData,read_put_other,read_put,entry.stackReg]
  · intro i fit
    unfold advance
    rw [saved_put .PC _ _ (.inl rfl),saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact (release_keeps initial u base i).trans (saved i fit)

end Discv5.PacketEncode.RISCV64
