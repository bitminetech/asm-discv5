import Proofs.Discv5NodeAddRISCV64FindTraceBounds
import Proofs.Discv5NodeAddRISCV64Equal

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

private theorem compare_no_delta (base : Address) (s : Machine)
    {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites) :
    findDelta base (findAccess (Discv5.NodeFind.RISCV64.childAccess
      (Discv5.Model.ByteEqual.RISCV64.observe (childPC base .equal) site s))) = 0#64 := by
  have bound := compareSite_extent member
  have value : (BitVec.ofNat 64 site.offset).toNat = site.offset := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold findDelta stackDeltaAt
  change (if childPC base .equal + BitVec.ofNat 64 site.offset = childPC base .find then _
    else if childPC base .equal + BitVec.ofNat 64 site.offset = childPC base .find + 114#64 then _ else _) = _
  have delta : childPC base .find = childPC base .equal + 6832#64 := by
    unfold childPC childOffset
    change base - 784#64 = base - 7616#64 + 6832#64
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  rw [delta,BitVec.add_assoc]
  have notEntry : childPC base .equal + BitVec.ofNat 64 site.offset ≠ childPC base .equal + 6832#64 := by
    intro h
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp h)
    rw [value] at same
    change site.offset = 6832 at same
    omega
  have notPop : childPC base .equal + BitVec.ofNat 64 site.offset ≠
      childPC base .equal + (6832#64 + 114#64) := by
    intro h
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp h)
    rw [value] at same
    change site.offset = 6946 at same
    omega
  simp only [if_neg notEntry,if_neg notPop]

theorem find_checked_replay {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {n finalDepth : Nat} (sp : s.regs.get? .x2 = some (stackPointer initial - BitVec.ofNat 64 n))
    {trace : List Discv5.NodeFind.RISCV64.Access}
    (replay : Discv5.NodeFind.RISCV64.Replay (childPC base .find) (resumePC base 76) s trace t)
    (depth : StackDepthPath (findDelta base) n (trace.map findAccess) finalDepth)
    (grants : ∀ e ∈ trace, EventGranted p initial base (findAccess e))
    (aligned : ∀ e ∈ trace, WordEventAligned (findAccess e)) :
    SafeReplay p initial base s (trace.map findAccess) t ∧ PeerReplay p initial base s (trace.map findAccess) t := by
  induction replay generalizing n with
  | done =>
    cases depth with
    | done bound => exact ⟨.done ⟨stack_at_depth entry bound sp,frame⟩, .done _⟩
  | @caller before after final tail site member atPC inner fetched decoded retired body ih =>
    cases depth with
    | next bounded motion rest =>
      have grant := grants _ List.mem_cons_self
      obtain ⟨post,stackAfter,commute⟩ := find_scalar_step entry frame member atPC
        (fun impossible => inner (Option.some.inj (atPC.symm.trans impossible))) retired sp grant
        (aligned _ List.mem_cons_self)
      rw [stack_path_register motion] at stackAfter
      obtain ⟨safe,peers⟩ := ih post stackAfter rest
        (fun e found => grants e (List.mem_cons_of_mem _ found))
        (fun e found => aligned e (List.mem_cons_of_mem _ found))
      have bound := (Discv5.NodeFind.RISCV64.geometry member).2.1
      have len : Discv5.NodeFind.RISCV64.image.length ≤ 120 := by decide +kernel
      have own : (childCode base .find).Contains (childPC base .find + BitVec.ofNat 64 site.offset) :=
        offset_in_region (entry.textValid (childCode base .find) (by simp [codeRegions])) (show site.offset < 120 by omega)
      have text : Text base (childPC base .find + BitVec.ofNat 64 site.offset) :=
        ⟨childCode base .find, by simp [codeRegions], own⟩
      have running : before.regs.get? .PC ≠ some (continuation initial) :=
        fun stopped => entry.linkOutside (Option.some.inj (atPC.symm.trans stopped) ▸ text)
      have step := NativeStep.find (.caller site member atPC inner fetched decoded retired (.done _)) own
      exact ⟨.next ⟨stack_at_depth entry bounded sp,frame⟩ grant running step safe,.next step commute peers⟩
  | @callee before after final tail site member atPC inner fetched decoded retired body ih =>
    rw [find_code_equal] at atPC grants aligned depth ⊢
    cases depth with
    | next bounded motion rest =>
      have grant := grants _ List.mem_cons_self
      obtain ⟨post,stackNoMotion,commute⟩ := compare_peer_retirement entry frame member atPC retired grant
      rw [compare_no_delta base before member] at motion
      have stackAfter := stackNoMotion _ sp
      have address := stack_path_register (a := stackPointer initial) motion
      rw [BitVec.add_zero] at address
      rw [address] at stackAfter
      obtain ⟨safe,peers⟩ := ih post stackAfter rest
        (fun e found => grants e (List.mem_cons_of_mem _ found))
        (fun e found => aligned e (List.mem_cons_of_mem _ found))
      have text : Text base (childPC base .equal + BitVec.ofNat 64 site.offset) :=
        ⟨childCode base .equal, by simp [codeRegions], offset_in_region
          (entry.textValid (childCode base .equal) (by simp [codeRegions])) (compareSite_extent member)⟩
      have running : before.regs.get? .PC ≠ some (continuation initial) :=
        fun stopped => entry.linkOutside (Option.some.inj (atPC.symm.trans stopped) ▸ text)
      have step := NativeStep.sameId (.next site member atPC fetched decoded retired (.done _))
      exact ⟨.next ⟨stack_at_depth entry bounded sp,frame⟩ grant running step safe,.next step commute peers⟩

end Discv5.NodeAdd.RISCV64
