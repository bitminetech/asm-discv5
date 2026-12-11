import Proofs.Discv5ShellReceiveARM64LinuxRecvReturn
import Equal.Discv5ShellEndpointARM64Linux

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ENREndpoint.ARM64 (allPerm_same read32_same)

private theorem endpoint_loaded {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) :
    Discv5.ShellEndpoint.ARM64.ImageLoaded .linux (endpointBase s.pc) t.mem := by
  intro i
  obtain ⟨aligned, exec, word⟩ := e.endpoint i
  have region : (endpointCode s).Valid := e.regions _ (by simp [executableRegions])
  have same (j : Nat) (fit : j < 4) :
      t.mem.cells (Discv5.ShellEndpoint.ARM64.sitePC (endpointBase s.pc) i + BitVec.ofNat 64 j) =
        s.mem.cells (Discv5.ShellEndpoint.ARM64.sitePC (endpointBase s.pc) i + BitVec.ofNat 64 j) := by
    apply frame_immutable e stable (r := endpointCode s) (by simp [executableRegions])
    apply offset_span region (off := 4 * i.val) (width := 4) ?_ j fit
    change 4 * i.val + 4 ≤ 136
    have hi := i.isLt
    omega
  exact ⟨aligned, (allPerm_same _ _ _ same).trans exec, (read32_same _ same).trans word⟩

private theorem valid_slice {r : Region} (valid : r.Valid) {off width : Nat}
    (fits : off + width ≤ r.size) : (Region.mk (r.base + BitVec.ofNat 64 off) width).Valid := by
  change (r.base + BitVec.ofNat 64 off).toNat + width ≤ 2^64
  have h : r.base.toNat + r.size ≤ 2^64 := valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have small : off % 2^64 ≤ off := Nat.mod_le _ _
  have sum : (r.base.toNat + off % 2^64) % 2^64 ≤ r.base.toNat + off % 2^64 := Nat.mod_le _ _
  omega

theorem endpoint_entry {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (running : t.status = .Running) (pc : t.pc = endpointBase s.pc)
    (stack : t.sp = localBase s) (link : continuation t = endpointLink s.pc)
    (inputAddr : t.readReg64 .x0 = localBase s + (64 : Address))
    (outputAddr : t.readReg64 .x1 = (eventStorage s).base + (16 : Address)) :
    Discv5.ShellEndpoint.ARM64.Entry .linux t := by
  have stackRegion := e.regions (frame s) (by simp [readableRegions])
  have eventRegion := e.regions (eventStorage s) (by simp [writableRegions])
  have codeRegion := e.regions (endpointCode s) (by simp [executableRegions])
  have source : Discv5.ShellEndpoint.ARM64.input t = (frame s).base + (80 : Address) := by
    change t.readReg64 .x0 = _
    rw [inputAddr, local_start, BitVec.add_assoc]
    rfl
  have target : Discv5.ShellEndpoint.ARM64.output t = (eventStorage s).base + (16 : Address) := outputAddr
  have resume : Discv5.ShellEndpoint.ARM64.continuation t = pcAt s.pc 60 := link
  have sourceInside {a : Address} (inside : Discv5.ShellSockaddr.ARM64.Within
      (Discv5.ShellEndpoint.ARM64.input t) 24 a) : (frame s).Contains a := by
    obtain ⟨j, fit, loc⟩ := inside
    rw [loc, source]
    exact offset_span stackRegion (off := 80) (width := 24) (by change 104 ≤ 240; decide) j fit
  have targetInside {a : Address} (inside : Discv5.ShellSockaddr.ARM64.Within
      (Discv5.ShellEndpoint.ARM64.output t) 32 a) : (eventStorage s).Contains a := by
    obtain ⟨j, fit, loc⟩ := inside
    rw [loc, target]
    exact offset_span eventRegion (off := 16) (width := 32) (by change 48 ≤ 1336; decide) j fit
  refine ⟨?_, running, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc]
    exact endpoint_loaded e stable
  · rw [pc]
    exact codeRegion
  · rw [source]
    exact valid_slice stackRegion (off := 80) (width := 24) (by change 104 ≤ 240; decide)
  · rw [target]
    exact valid_slice eventRegion (off := 16) (width := 32) (by change 48 ≤ 1336; decide)
  · rw [source]
    exact read_permission stable (e.reads (frame s) (by simp [readableRegions]))
      (off := 80) (width := 24) (by change 104 ≤ 240; decide)
  · rw [target]
    exact write_permission stable (e.writes (eventStorage s) (by simp [writableRegions]))
      (off := 16) (width := 32) (by change 48 ≤ 1336; decide)
  · intro a left right
    exact e.outputApart a (sourceInside left) (targetInside right)
  · intro a near writes
    obtain ⟨j, fit, location⟩ := near
    have fromCode : (endpointCode s).Contains a := by
      rw [location, pc]
      exact Discv5.Bucket.ARM64.offset_in codeRegion fit
    exact e.immutable (endpointCode s) (by simp [executableRegions])
      (eventStorage s) (by simp [writableRegions]) a fromCode (targetInside writes)
  · rintro ⟨i, fit, location⟩
    rw [pc, resume, pcAt, endpointBase, BitVec.sub_eq_add_neg, BitVec.add_assoc] at location
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj s.pc).mp location)
    change 240 = (18446744073709550768 + i % 18446744073709551616) % 18446744073709551616 at same
    omega
  · rw [resume]
    exact (code_at e stable 60).1
  · rw [resume]
    exact (code_at e stable 60).2.1
  · rw [stack]
    exact local_aligned e

end Discv5.ShellReceive.ARM64.Linux
