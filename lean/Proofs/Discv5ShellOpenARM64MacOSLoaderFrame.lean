import Proofs.Discv5ShellOpenARM64MacOSHelper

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

open Discv5.Bucket.ARM64 (savePair sp_aligned read64_write64 read64_write64_disjoint)

omit host in
theorem resolver_member (s : State) : resolverRegion s ∈ executableRegions s := by
  simp [executableRegions]

theorem loader_write (s : State) : loaderFrame s ∈ systemWrites s := by
  simp [systemWrites]

theorem loader_read (s : State) : loaderFrame s ∈ readableRegions s := by
  simp [readableRegions]

theorem loader_span (e : Entry ep owner) {off n : Nat} (fit : off + n ≤ 16) :
    ∀ i < n, (loaderFrame owner).Contains ((loaderFrame owner).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
  offset_span (e.regions (loaderFrame owner) (by simp [loader_read])) fit

theorem loader_grant (e : Entry ep owner) (fr : Frame owner s) {off : Nat} (fit : off + 8 ≤ 16) :
    s.mem.canWrite ((loaderFrame owner).base + BitVec.ofNat 64 off) 8 = true :=
  write_permission fr (e.writes _ (List.mem_append_right _ (loader_write owner))) fit

theorem loader_aligned (e : Entry ep owner) : (loaderFrame owner).base.toNat % 16 = 0 := by
  have room := e.stackRoom
  have aligned := e.stackAligned
  change (owner.sp - 208#64 - 16#64).toNat % 16 = 0
  rw [BitVec.sub_sub, BitVec.toNat_sub_of_le (show 224 ≤ owner.sp.toNat from room)]
  change (owner.sp.toNat - 224) % 16 = 0
  omega

def pushedIndex (owner s : State) : State :=
  let p := (loaderFrame owner).base
  ((savePair s p (.gpr 16) (.gpr 17)).writeReg64 .sp p).advancePC

omit host in
private theorem pushEffect (base : Address) (u : State) (p : Address)
    (align : u.spAligned = true) (address : u.sp + (-16#64) = p)
    (first : u.mem.canWrite p 8 = true) (second : u.mem.canWrite (p + 8) 8 = true) :
    (userProgram base).evalInst (.stp .W64 (.gpr 16) (.gpr 17) (.PreIndex .sp (-16))) u =
      ((savePair u p (.gpr 16) (.gpr 17)).writeReg64 .sp p).advancePC := by
  subst p
  change (if !u.spAligned then _ else _) = _
  rw [align]
  change (if !(u.mem.canWrite (u.sp + (-16#64)) 8 && u.mem.canWrite (u.sp + (-16#64) + 8) 8)
    then _ else _) = _
  rw [first, second]
  rfl


theorem pushIndex (e : Entry ep owner) (fr : Frame owner s) (stack : s.sp = localBase owner) :
    (userProgram owner.pc).evalInst (.stp .W64 (.gpr 16) (.gpr 17) (.PreIndex .sp (-16))) s =
      pushedIndex owner s := by
  have align : s.spAligned = true := sp_aligned (by rw [stack]; exact local_aligned e)
  have first : s.mem.canWrite (loaderFrame owner).base 8 = true := by
    simpa only [BitVec.add_zero] using loader_grant e fr (off := 0) (by decide)
  have second : s.mem.canWrite ((loaderFrame owner).base + 8) 8 = true :=
    loader_grant e fr (off := 8) (by decide)
  have addr : s.sp + (-16#64) = (loaderFrame owner).base := by
    rw [stack, ← BitVec.sub_eq_add_neg]; rfl
  exact pushEffect _ _ _ align addr first second

theorem pushed_frame_ok (e : Entry ep owner) (fr : Frame owner s) : Frame owner (pushedIndex owner s) := by
  let p := (loaderFrame owner).base
  let t := s.setMem (s.mem.write64 p (s.readReg64 (.gpr 16)))
  have first : Frame owner t := by
    apply frame_write fr
    intro i hi
    refine ⟨_, List.mem_append_right _ (loader_write owner), ?_⟩
    simpa only [BitVec.add_zero] using loader_span e (off := 0) (n := 8) (by decide) i hi
  have second := frame_write first (p+8) (s.readReg64 (.gpr 17))
    (fun i hi => ⟨_, List.mem_append_right _ (loader_write owner), loader_span e (off := 8) (n := 8)
      (by decide) i hi⟩)
  exact frame_same_memory rfl second

omit host in
theorem pushed_values (owner s : State) :
    let t := pushedIndex owner s
    t.mem.read64 t.sp = s.readReg64 (.gpr 16) ∧ t.mem.read64 (t.sp + 8) = s.readReg64 (.gpr 17) := by
  let p := (loaderFrame owner).base
  let m := (s.mem.write64 p (s.readReg64 (.gpr 16))).write64 (p + 8) (s.readReg64 (.gpr 17))
  change m.read64 p = _ ∧ m.read64 (p + 8) = _
  refine ⟨?_, read64_write64 _ _ _⟩
  unfold m
  rw [read64_write64_disjoint, read64_write64]
  intro i hi
  rintro ⟨j, hj, same⟩
  rw [BitVec.add_assoc] at same
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp same)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
  change i % 2^64 = (8 + j % 2^64) % 2^64 at eq
  omega

end Discv5.ShellOpen.ARM64.MacOS
