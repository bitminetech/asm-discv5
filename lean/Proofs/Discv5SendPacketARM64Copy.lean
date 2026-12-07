import Proofs.Discv5SendPacketARM64Payload
import Proofs.Discv5SendPacketARM64Reserve

namespace Discv5.SendPacket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (write_permission sitePC)
open Discv5.Bucket.ARM64 (offset_in wordBytes write64_bytes)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 5000
set_option maxHeartbeats 650000

theorem copy_boundary {actual : Nat} {s v : State} (entry : Entry actual s)
    (boundary : Boundary s v.mem) (fits : Fits s) (result : v.readReg64 (.gpr 22) = (actionBytes s).base) :
    Boundary s (lengthStore s v).mem := by
  have memory : (lengthStore s v).mem = v.mem.writeBytes ((actionBytes s).base + 48#64) (wordBytes (v.readReg64 (.gpr 21))) := by
    change v.mem.write64 (v.readReg64 (.gpr 22) + 48#64) (v.readReg64 (.gpr 21)) = _
    rw [result, write64_bytes]
  rw [memory]
  refine boundary.write _ _ ?_
  intro i hi
  change i < 8 at hi
  apply action_inside_loan entry fits
  rw [BitVec.add_assoc, show 48#64 = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
  exact offset_in (action_extent_valid entry fits) (by change 48 + i < length (packetLength s); have := (packet_length_bounds (packetLength s)).1; omega)

structure CopySpec (s : State) (c : State) (source : Region) (offset : Nat) (resume : Site) : Prop where
  start : c.pc = copyPC s.pc
  dst : Discv5.Copy.ARM64.destination c = (actionBytes s).base + BitVec.ofNat 64 offset
  src : Discv5.Copy.ARM64.source c = source.base
  size : Discv5.Copy.ARM64.size c = source.size
  link : Discv5.Copy.ARM64.continuation c = sitePC s.pc resume
  live : c.status = .Running
  sp : c.sp = (stack s).base
  span : offset + source.size ≤ length (packetLength s)
  interior : 0 < offset
  sourceValid : source.Valid
  sourceReadable : s.mem.canRead source.base source.size = true
  sourceLoan : source ∈ readRegions s

theorem copy_destination_inside {actual : Nat} {s c : State} {source : Region} {offset : Nat} {resume : Site}
    (entry : Entry actual s) (fits : Fits s) (spec : CopySpec s c source offset resume)
    {a : Address} (inside : Within (Discv5.Copy.ARM64.destination c) (Discv5.Copy.ARM64.size c) a) :
    (actionBytes s).Contains a := by
  rw [spec.dst, spec.size] at inside
  obtain ⟨i, valid, rfl⟩ := inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (action_extent_valid entry fits) (by
    change offset + i < length (packetLength s)
    have h := spec.span
    omega)

theorem call_copy_entry {actual : Nat} {s c : State} {source : Region} {offset : Nat} {resume : Site}
    (entry : Entry actual s) (boundary : Boundary s c.mem) (fits : Fits s)
    (spec : CopySpec s c source offset resume) :
    Discv5.Copy.ARM64.Entry c := by
  have copyNat : (copyPC s.pc).toNat = s.pc.toNat - 6512 :=
    BitVec.toNat_sub_of_le entry.codeBelow
  have resumeIn : (callerCode s).Contains (sitePC s.pc resume) :=
    offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) (by
      change 4 * resume.val < 136
      have h := resume.isLt
      omega)
  have separate : ¬Within c.pc 48 (Discv5.Copy.ARM64.continuation c) := by
    rw [spec.start, spec.link]
    intro geom
    obtain ⟨i, fit, atI⟩ := geom
    have inside := offset_in (entry.codeValid (copyCode s) (by simp [imageRegions])) fit
    change (copyCode s).Contains (copyPC s.pc + BitVec.ofNat 64 i) at inside
    rw [← atI] at inside
    change (copyPC s.pc).toNat ≤ (sitePC s.pc resume).toNat ∧
      (sitePC s.pc resume).toNat < (copyPC s.pc).toNat + 48 at inside
    change s.pc.toNat ≤ (sitePC s.pc resume).toNat ∧
      (sitePC s.pc resume).toNat < s.pc.toNat + 136 at resumeIn
    have low := entry.codeBelow
    omega
  have rom : Discv5.Copy.ARM64.ImageLoaded c.pc c.mem := by
    rw [spec.start]
    exact boundary.copyImage entry
  have toLoan {a : Address} (d : Within (Discv5.Copy.ARM64.destination c) (Discv5.Copy.ARM64.size c) a) :=
    action_inside_loan entry fits a (copy_destination_inside entry fits spec d)
  refine {
    cursor := { live := ⟨rom, spec.live, separate⟩
                count := rfl
                writable := ?_
                readable := ?_
                codeSeparate := ?_
                buffersSeparate := ?_ }
    codeValid := by rw [spec.start]; exact entry.codeValid (copyCode s) (by simp [imageRegions])
    sourceValid := by rw [spec.src, spec.size]; exact spec.sourceValid
    outputValid := ?_
    stackAligned := by rw [spec.sp]; exact stack_aligned entry
    returnAligned := by rw [spec.link]; exact (entry.callerImage resume).1
    returnExecutable := by rw [spec.link]; exact (boundary.callerImage entry resume).2.1
  }
  · change c.mem.canWrite (Discv5.Copy.ARM64.destination c) (Discv5.Copy.ARM64.size c) = true
    rw [spec.dst, spec.size]
    exact payload_writable entry boundary fits offset source.size spec.span
  · change c.mem.canRead (Discv5.Copy.ARM64.source c) (Discv5.Copy.ARM64.size c) = true
    rw [spec.src, spec.size]
    rw [Discv5.ENREndpoint.ARM64.canRead_same source.base source.size (fun i hi =>
      boundary.inputCells entry spec.sourceLoan (offset_in spec.sourceValid hi))]
    exact spec.sourceReadable
  · intro a h d
    rw [spec.start] at h
    obtain ⟨i, fit, rfl⟩ := h
    have inside := offset_in (entry.codeValid (copyCode s) (by simp [imageRegions])) fit
    exact entry.bufferApart (copyCode s) (by simp [readRegions, imageRegions]) _ inside (toLoan d)
  · intro a h d
    change Within (Discv5.Copy.ARM64.source c) (Discv5.Copy.ARM64.size c) a at h
    rw [spec.src, spec.size] at h
    obtain ⟨i, fit, rfl⟩ := h
    exact entry.bufferApart source spec.sourceLoan _ (offset_in spec.sourceValid fit) (toLoan d)
  · rw [spec.dst, spec.size]
    have valid := action_extent_valid entry fits
    change (actionBytes s).base.toNat + length (packetLength s) ≤ 2^64 at valid
    change ((actionBytes s).base + BitVec.ofNat 64 offset).toNat + source.size ≤ 2^64
    have span := spec.span
    have small : offset < 2^64 := by
      have bound := (packet_length_bounds (packetLength s)).2.1
      have n := entry.lengthLimit
      change packetLength s ≤ 1280 at n
      omega
    by_cases empty : source.size = 0
    · rw [empty, Nat.add_zero]
      exact Nat.le_of_lt (BitVec.isLt _)
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]
      omega

abbrev CheckedCopy := Equal Discv5.Copy.ARM64.requirements

structure Copied (s c t : State) (events : List Discv5.Copy.ARM64.Observation)
    (source : Region) (offset : Nat) (resumeSite : Site) : Prop where
  native : Discv5.Copy.ARM64.Completed c t events
  budget : events.length = 6 * (source.size / 8) + 5 * (source.size % 8) + 4
  bound : events.length ≤ 5 * source.size + 4
  resume : t.pc = sitePC s.pc resumeSite
  kept : Discv5.Copy.ARM64.kept t = Discv5.Copy.ARM64.kept c
  bytes : Discv5.Copy.ARM64.readBytes t.mem ((actionBytes s).base + BitVec.ofNat 64 offset) source.size =
    Discv5.Copy.ARM64.readBytes c.mem source.base source.size
  outside : ∀ a, ¬Within ((actionBytes s).base + BitVec.ofNat 64 offset) source.size a → t.mem.cells a = c.mem.cells a
  boundary : Boundary s t.mem

theorem copy_observations {actual : Nat} {s c t : State} {source : Region} {offset : Nat} {resume : Site}
    {events : List Discv5.Copy.ARM64.Observation}
    (checked : CheckedCopy) (entry : Entry actual s) (boundary : Boundary s c.mem) (fits : Fits s)
    (spec : CopySpec s c source offset resume) (run : Discv5.Copy.ARM64.Completed c t events)
    (budget : events.length = 6 * (source.size / 8) + 5 * (source.size % 8) + 4)
    (bound : events.length ≤ 5 * source.size + 4) :
    Copied s c t events source offset resume := by
  have valid := call_copy_entry entry boundary fits spec
  obtain ⟨pc, kept⟩ := checked.abi c t events valid run
  obtain ⟨_, bytes⟩ := checked.reference c t events valid run
  obtain ⟨_, frame, perms⟩ := checked.memorySafety c t events valid run
  rw [spec.dst, spec.src, spec.size] at bytes
  rw [spec.dst, spec.size] at frame
  refine ⟨run, budget, bound, pc.trans spec.link, kept, bytes, frame,
    ⟨fun a => (perms a).trans (boundary.perms a), ?_⟩⟩
  intro a noStack noLoan
  exact (frame a (fun d => noLoan (action_inside_loan entry fits a
    (copy_destination_inside entry fits spec (by rwa [spec.dst, spec.size]))))).trans
      (boundary.cells a noStack noLoan)

theorem invoke_copy {actual : Nat} {s c : State} {source : Region} {offset : Nat} {resume : Site}
    (checked : CheckedCopy) (entry : Entry actual s) (boundary : Boundary s c.mem) (fits : Fits s)
    (spec : CopySpec s c source offset resume) :
    ∃ t events, Copied s c t events source offset resume := by
  have ready := call_copy_entry entry boundary fits spec
  obtain ⟨t, events, ran, _, budget, bound, _⟩ := checked.termination c ready
  rw [spec.size] at budget bound
  exact ⟨t, events, copy_observations checked entry boundary fits spec ran budget bound⟩

end Discv5.SendPacket.ARM64
