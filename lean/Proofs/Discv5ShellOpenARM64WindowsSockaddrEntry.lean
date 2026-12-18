import Equal.Discv5ShellSockaddrARM64Windows
import Proofs.Discv5ShellOpenARM64WindowsConfigure

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.ENREndpoint.ARM64 (read64_same allPerm_same read32_same)

theorem subregion_valid {r : Region} (valid : r.Valid) {off width : Nat}
    (fits : off + width ≤ r.size) : (Region.mk (r.base + BitVec.ofNat 64 off) width).Valid := by
  change (r.base + BitVec.ofNat 64 off).toNat + width ≤ 2 ^ 64
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have first := Nat.mod_le off (2 ^ 64)
  have second := Nat.mod_le (r.base.toNat + off % (2 ^ 64)) (2 ^ 64)
  omega

theorem childLive (e : Entry ep s) (r : Region) (member : r ∈ executableRegions s) :
    r.base ≠ continuation s := by
  intro same
  apply e.returnOutside r member
  rw [← same]
  exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by
    rw [executableRegions, List.mem_append] at member
    rcases member with member | stub
    · simp at member
      rcases member with rfl | rfl | rfl <;> exact of_decide_eq_true rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp stub
      exact of_decide_eq_true rfl)⟩

theorem socketImage (e : Entry ep s) (stable : Frame s u) :
    Discv5.ShellSockaddr.ARM64.ImageLoaded .windows (sockaddrBase s.pc) u.mem := by
  intro slot
  obtain ⟨aligned, exec, word⟩ := e.sockaddr slot
  have same (j : Nat) (fits : j < 4) :
      u.mem.cells (Discv5.ShellSockaddr.ARM64.sitePC (sockaddrBase s.pc) slot.val + BitVec.ofNat 64 j) =
      s.mem.cells (Discv5.ShellSockaddr.ARM64.sitePC (sockaddrBase s.pc) slot.val + BitVec.ofNat 64 j) := by
    apply frame_immutable e stable (r := sockaddrCode s) (by simp [executableRegions])
    apply offset_span (e.regions _ (by simp [executableRegions])) (off := 4 * slot.val) (width := 4) _ j fits
    change 4 * slot.val + 4 ≤ 148
    have inside : slot.val < 37 := slot.isLt
    omega
  exact ⟨aligned, (allPerm_same _ _ _ same).trans exec, (read32_same _ same).trans word⟩

theorem inputPreserved (e : Entry ep s) (stable : Frame s u)
    (source : u.readReg64 .x0 = (input s).base) :
    Discv5.ShellSockaddr.ARM64.Encoded u ep := by
  have same (k : Nat) (fit : k < 32) :
      u.mem.cells ((input s).base + BitVec.ofNat 64 k) = s.mem.cells ((input s).base + BitVec.ofNat 64 k) :=
    frame_immutable e stable (r := input s) (by simp)
      (Discv5.Bucket.ARM64.offset_in (e.regions _ (by simp [readableRegions])) fit)
  have bytes (k : Nat) (fit : k < 32) :
      u.mem.read8 ((input s).base + BitVec.ofNat 64 k) = s.mem.read8 ((input s).base + BitVec.ofNat 64 k) := by
    simp only [Memory.read8, same k fit]
  have first : u.mem.read64 (input s).base = s.mem.read64 (input s).base :=
    read64_same _ (fun j hj => same j (by omega))
  have tag := tag_value e stable
  have before := e.encoded
  cases ep with
  | ipv4 addr port =>
    simp only [Discv5.ShellSockaddr.ARM64.Encoded, Discv5.ShellSockaddr.ARM64.tag,
      Discv5.ShellSockaddr.ARM64.input, source]
    exact ⟨before.1, tag, first.trans before.2.2.1,
      fun j => (bytes _ (by omega)).trans (before.2.2.2.1 j),
      fun j hj => (bytes _ (by omega)).trans (before.2.2.2.2 j hj)⟩
  | ipv6 addr port =>
    simp only [Discv5.ShellSockaddr.ARM64.Encoded, Discv5.ShellSockaddr.ARM64.tag,
      Discv5.ShellSockaddr.ARM64.input, source]
    exact ⟨before.1, tag, first.trans before.2.2.1,
      fun j => (bytes _ (by omega)).trans (before.2.2.2 j)⟩

theorem socketEntry (e : Entry ep s) (w : Working s u v)
    (atChild : u.pc = sockaddrBase s.pc) (link : continuation u = pcAt s.pc 73)
    (source : u.readReg64 .x0 = (input s).base) (dest : u.readReg64 .x2 = (scratch s).address) :
    Discv5.ShellSockaddr.ARM64.Entry .windows u := by
  have returning := code_at e w.frame 73
  have codeValid := e.regions (sockaddrCode s) (by simp [executableRegions])
  have inputValid := e.regions (input s) (by simp [readableRegions])
  have stack := e.regions (frame s) (by simp [writableRegions])
  have read := w.frame.2.2 _ _ (e.reads (input s) (by simp [readableRegions]))
  have write := local_writable e w.frame (off := 0) (width := 32) (by decide)
  have start (j : Nat) (hj : j < 32) :
      (frame s).Contains ((scratch s).address + BitVec.ofNat 64 j) := by
    simpa only [BitVec.add_zero] using local_span e (off := 0) (width := 32) (by decide) j hj
  have typed := inputPreserved e w.frame source
  constructor
  · rw [atChild]; exact socketImage e w.frame
  · exact w.running
  · rw [atChild]; exact codeValid
  · unfold Discv5.ShellSockaddr.ARM64.input; rw [source]; exact inputValid
  · unfold Discv5.ShellSockaddr.ARM64.output; rw [dest]
    simpa only [BitVec.add_zero] using subregion_valid stack (off := 0) (width := 32) (of_decide_eq_true rfl)
  · unfold Discv5.ShellSockaddr.ARM64.input; rw [source]; exact read
  · unfold Discv5.ShellSockaddr.ARM64.output; rw [dest]; simpa only [BitVec.add_zero] using write
  · unfold Discv5.ShellSockaddr.ARM64.input Discv5.ShellSockaddr.ARM64.output
    rw [source, dest]
    rintro a ⟨j, hj, eq⟩ ⟨k, hk, rfl⟩
    apply e.immutable (input s) (by simp) (frame s) (by simp [writableRegions]) _
      _ (start k hk)
    erw [eq]; exact Discv5.Bucket.ARM64.offset_in inputValid hj
  · unfold Discv5.ShellSockaddr.ARM64.output
    rw [atChild, dest]
    rintro a ⟨j, hj, eq⟩ ⟨k, hk, rfl⟩
    apply e.immutable (sockaddrCode s) (by simp [executableRegions]) (frame s)
      (by simp [writableRegions]) _ _ (start k hk)
    erw [eq]; exact Discv5.Bucket.ARM64.offset_in codeValid hj
  · change ¬ Within u.pc 148 (continuation u)
    rw [atChild, link]
    rintro ⟨k, hk, eq⟩
    change s.pc + 292#64 = s.pc - 480#64 + BitVec.ofNat 64 k at eq
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_right_inj] at eq
    have bad := congrArg BitVec.toNat eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at bad
    change 292 = (18446744073709551136 + k % 2^64) % 2^64 at bad
    omega
  · change (continuation u).toNat % 4 = 0
    rw [link]; exact returning.1
  · change u.mem.canExec (continuation u) 4 = true
    rw [link]; exact returning.2.1
  · rw [w.stack]; exact local_aligned e
  · cases ep with
    | ipv4 _ _ => exact .inl typed.2.1
    | ipv6 _ _ => exact .inr typed.2.1

end Discv5.ShellOpen.ARM64.Windows
