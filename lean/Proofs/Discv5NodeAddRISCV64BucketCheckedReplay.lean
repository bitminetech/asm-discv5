import Proofs.Discv5NodeAddRISCV64BucketDepth
import Proofs.Discv5NodeAddRISCV64DistanceScalar

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option maxRecDepth 30000

private theorem depth_alignment {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (n : Nat)
    (fit : n ≤ 256) (alignment : n % 8 = 0) :
    (stackPointer s - BitVec.ofNat 64 n).toNat % 8 = 0 := by
  have above := entry.stackBelow
  have same := entry.stackAligned
  have count : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (show BitVec.ofNat 64 n ≤ stackPointer s by
    change (BitVec.ofNat 64 n).toNat ≤ (stackPointer s).toNat
    rw [count]
    omega), count]
  omega

theorem bucket_checked_replay {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {n z : Nat} (sp : s.regs.get? .x2 = some (stackPointer initial - BitVec.ofNat 64 n))
    (aligned : n % 8 = 0) {trace : List Access}
    (run : Discv5.Bucket.RISCV64.BodyReplay (childPC base .bucket) (resumePC base 128) s trace t)
    (plan : StackDepthPath (bucketDelta base) n trace z)
    (grants : ∀ e ∈ trace, EventGranted p initial base e) :
    SafeReplay p initial base s trace t ∧ PeerReplay p initial base s trace t ∧
      Frame p initial t ∧ t.regs.get? .x2 = some (stackPointer initial - BitVec.ofNat 64 z) := by
  induction run generalizing n with
  | done =>
    cases plan with
    | done bound => exact ⟨.done ⟨stack_at_depth entry bound sp,frame⟩,.done _,frame,sp⟩
  | @next before after final tail site member pc internal fetched decoded retired body ih =>
    cases plan with
    | next bounded motion rest =>
      have grant := grants _ List.mem_cons_self
      obtain ⟨post,next,commute⟩ := bucket_scalar_step entry frame member pc
        (fun impossible => internal (Option.some.inj (pc.symm.trans impossible))) retired sp grant
        (depth_alignment entry _ bounded aligned)
      rw [stack_path_register motion] at next
      have alignedDelta : (bucketDelta base (Discv5.Bucket.RISCV64.observed before
          (childPC base .bucket + BitVec.ofNat 64 site.offset) site)).toNat % 8 = 0 := by
        unfold bucketDelta stackDeltaAt
        split
        · decide
        · split <;> decide
      have depthBound : ∀ {m z : Nat} {trace : List Access}, StackDepthPath (bucketDelta base) m trace z → m ≤ 256 := by
        intro m z trace proof
        cases proof <;> assumption
      have postAlign := stack_depth_next_alignment bounded (depthBound rest) aligned alignedDelta motion
      obtain ⟨safe,peers,finish,out⟩ := ih post next postAlign rest
        (fun e present => grants e (List.mem_cons_of_mem _ present))
      have upper := (Discv5.Bucket.RISCV64.geometry member).2.2
      have text : Text base (childPC base .bucket + BitVec.ofNat 64 site.offset) :=
        ⟨childCode base .bucket, by simp [codeRegions],
          offset_in_region (entry.textValid (childCode base .bucket) (by simp [codeRegions]))
            (show site.offset < 84 by omega)⟩
      have running : before.regs.get? .PC ≠ some (continuation initial) :=
        fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ text)
      have step := NativeStep.bucket (.next site member pc internal fetched decoded retired (.done _))
      exact ⟨.next ⟨stack_at_depth entry bounded sp,frame⟩ grant running step safe,
        .next step commute peers,finish,out⟩

theorem distance_checked_replay {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (sp : s.regs.get? .x2 = some (stackPointer initial - 256#64))
    {trace : List Discv5.LogDistance.RISCV64.Access}
    (run : Discv5.LogDistance.RISCV64.Retires (logCode base).base s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (distanceAccess e)) :
    SafeReplay p initial base s (trace.map distanceAccess) t ∧
    PeerReplay p initial base s (trace.map distanceAccess) t ∧
    Frame p initial t ∧ t.regs.get? .x2 = some (stackPointer initial - 256#64) := by
  induction run with
  | done => exact ⟨.done ⟨stack_at_depth entry (n := 256) (by decide) sp,frame⟩,.done _,frame,sp⟩
  | @next before after final tail site member pc fetch decode retire keep rest ih =>
    have grant := grants _ List.mem_cons_self
    obtain ⟨post,stack,commute⟩ := distance_scalar_step entry frame member pc retire keep sp grant
    obtain ⟨safe,peers,finish,out⟩ := ih post stack (fun e present => grants e (List.mem_cons_of_mem _ present))
    have bound := (Discv5.LogDistance.RISCV64.site_geometry member).2.2
    have text : Text base ((logCode base).base + BitVec.ofNat 64 site.offset) :=
      ⟨logCode base, by simp [codeRegions],offset_in_region
        (entry.textValid (logCode base) (by simp [codeRegions])) (show site.offset < 64 by omega)⟩
    have running : before.regs.get? .PC ≠ some (continuation initial) :=
      fun stopped => entry.linkOutside (Option.some.inj (pc.symm.trans stopped) ▸ text)
    have step := NativeStep.distance (.next site member pc fetch decode retire keep (.done _))
    exact ⟨.next ⟨stack_at_depth entry (n := 256) (by decide) sp,frame⟩ grant running step safe,
      .next step commute peers,finish,out⟩

end Discv5.NodeAdd.RISCV64
