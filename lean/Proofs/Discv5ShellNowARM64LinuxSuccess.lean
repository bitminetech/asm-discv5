import Proofs.Discv5ShellNowARM64LinuxStatus

namespace Discv5.ShellNow.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (canRead_split)
open Discv5.ShellNow (Timespec)

set_option maxRecDepth 7500
set_option maxHeartbeats 2500000

def sampleLoaded (c : Completion) (s : State) (sample : Timespec) : State :=
  (((chosen c s 8).writeReg64 (.gpr 9) sample.seconds).writeReg64 (.gpr 10) sample.nanoseconds).advancePC

def writeNext (s : State) (reg : Reg) (value : Address) : State :=
  (s.writeReg64 reg value).advancePC

def scaleFactor (c : Completion) (s : State) (sample : Timespec) : State :=
  writeNext (sampleLoaded c s sample) (.gpr 11) 1000

def scaledSeconds (c : Completion) (s : State) (sample : Timespec) : State :=
  writeNext (scaleFactor c s sample) .x0 (sample.seconds * 1000)

def divisorLow (c : Completion) (s : State) (sample : Timespec) : State :=
  writeNext (scaledSeconds c s sample) (.gpr 11) 16960

def divisorReady (c : Completion) (s : State) (sample : Timespec) : State :=
  writeNext (divisorLow c s sample) (.gpr 11) 1000000

def millis (sample : Timespec) : Address := sample.seconds * 1000 + sample.nanoseconds / 1000000

def truncatedNS (c : Completion) (s : State) (sample : Timespec) : State :=
  writeNext (divisorReady c s sample) (.gpr 10) (sample.nanoseconds / 1000000)

def calculated (c : Completion) (s : State) (sample : Timespec) : State :=
  writeNext (truncatedNS c s sample) .x0 (millis sample)

def successTrace (s : State) : List Observation :=
  [loadSample s, quiet s 9, quiet s 10, quiet s 11, quiet s 12, quiet s 13, quiet s 14]

private theorem read_sample (c : Completion) {s : State} (entry : Entry s) (sample : Timespec)
    (reply : c.reply = .time sample) :
    (program s.pc c).evalInst instructions[8]! (chosen c s 8) = sampleLoaded c s sample := by
  let u := chosen c s 8
  have stack : u.sp = buffer s := rfl
  have aligned : u.sp.toNat % 16 = 0 := by
    rw [stack]
    unfold buffer
    rw [BitVec.toNat_sub_of_le entry.stackRoom]
    have a := entry.stackAligned
    have b := entry.stackRoom
    change (s.sp.toNat - 16) % 16 = 0
    omega
  have both : u.mem.canRead (buffer s) 16 = true := by
    change (c.memory s.mem (buffer s)).canRead (buffer s) 16 = true
    rw [Completion.memory, reply]
    exact sample_readable _ _ _ entry.stackRead
  have halves : u.mem.canRead (buffer s) 8 = true ∧ u.mem.canRead (buffer s + 8#64) 8 = true := by
    have halves := canRead_split u.mem (buffer s) 8 8
    exact Bool.and_eq_true_iff.mp (halves ▸ both)
  have pair : u.mem.read64 (buffer s) = sample.seconds ∧ u.mem.read64 (buffer s + 8#64) = sample.nanoseconds := by
    change (c.memory s.mem (buffer s)).read64 (buffer s) = sample.seconds ∧
      (c.memory s.mem (buffer s)).read64 (buffer s + 8#64) = sample.nanoseconds
    rw [Completion.memory, reply]
    exact sample_words _ _ _
  have allowed : u.spAligned = true := Discv5.Bucket.ARM64.sp_aligned aligned
  have native : (program s.pc c).evalInst (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 0)) u =
      ((u.writeReg64 (.gpr 9) sample.seconds).writeReg64 (.gpr 10) sample.nanoseconds).advancePC := by
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, allowed, State.readReg64, stack, halves.1, halves.2, pair.1, pair.2, State.writeReg,
      Memory.readSized]
  exact native

private theorem nextQuiet {c : Completion} {s u v : State} (entry : Entry s) (site : Fin 17)
    (atSite : u.pc = sitePC s.pc site.val) (running : u.status = .Running)
    (frame : Frame (buffer s) s.mem u.mem)
    (effect : (program s.pc c).evalInst instructions[site.val]! u = v)
    (observed : observe c instructions[site.val]! u = ⟨u.pc, none, none⟩) :
    Prefix s.pc (continuation s) c u [quiet s site.val] v := by
  have h := retire c entry site atSite running frame effect
  rw [observed, atSite] at h
  exact h

theorem success (c : Completion) {s : State} (entry : Entry s) (sample : Timespec)
    (reply : c.reply = .time sample) :
    Prefix s.pc (continuation s) c (chosen c s 8) (successTrace s) (calculated c s sample) := by
  have frame : Frame (buffer s) s.mem (chosen c s 8).mem := memory_frame c _ _
  have p9 : (sampleLoaded c s sample).pc = sitePC s.pc 9 := site_advance s.pc 8
  have p10 : (scaleFactor c s sample).pc = sitePC s.pc 10 := by
    change (sampleLoaded c s sample).pc + 4#64 = _
    rw [p9, site_advance]
  have p11 : (scaledSeconds c s sample).pc = sitePC s.pc 11 := by
    change (scaleFactor c s sample).pc + 4#64 = _
    rw [p10, site_advance]
  have p12 : (divisorLow c s sample).pc = sitePC s.pc 12 := by
    change (scaledSeconds c s sample).pc + 4#64 = _
    rw [p11, site_advance]
  have p13 : (divisorReady c s sample).pc = sitePC s.pc 13 := by
    change (divisorLow c s sample).pc + 4#64 = _
    rw [p12, site_advance]
  have p14 : (truncatedNS c s sample).pc = sitePC s.pc 14 := by
    change (divisorReady c s sample).pc + 4#64 = _
    rw [p13, site_advance]
  have load := retire (current := chosen c s 8) c entry ⟨8, by decide⟩ rfl entry.running frame
    (read_sample c entry sample reply)
  change Prefix s.pc (continuation s) c (chosen c s 8) [⟨sitePC s.pc 8, some (buffer s + 0#64,16),none⟩]
    (sampleLoaded c s sample) at load
  rw [BitVec.add_zero] at load
  have scale := nextQuiet entry ⟨9, by decide⟩ p9 entry.running frame
    (show (program s.pc c).evalInst instructions[9]! (sampleLoaded c s sample) = scaleFactor c s sample from rfl) rfl
  have product := nextQuiet entry ⟨10, by decide⟩ p10 entry.running frame
    (show (program s.pc c).evalInst instructions[10]! (scaleFactor c s sample) = scaledSeconds c s sample from by
      change writeNext (scaleFactor c s sample) .x0 (0#64 + sample.seconds * 1000) = _
      rw [BitVec.zero_add]
      rfl) rfl
  have low := nextQuiet entry ⟨11, by decide⟩ p11 entry.running frame
    (show (program s.pc c).evalInst instructions[11]! (scaledSeconds c s sample) = divisorLow c s sample from rfl) rfl
  have high := nextQuiet entry ⟨12, by decide⟩ p12 entry.running frame
    (show (program s.pc c).evalInst instructions[12]! (divisorLow c s sample) = divisorReady c s sample from by
      change writeNext (divisorLow c s sample) (.gpr 11)
        ((16960#64 &&& ~~~(0xffff#64 <<< (16 : Nat))) ||| (15#64 <<< (16 : Nat))) =
        writeNext (divisorLow c s sample) (.gpr 11) 1000000
      congr 1) rfl
  have quotient := nextQuiet entry ⟨13, by decide⟩ p13 entry.running frame
    (show (program s.pc c).evalInst instructions[13]! (divisorReady c s sample) = truncatedNS c s sample from rfl) rfl
  have sum := nextQuiet entry ⟨14, by decide⟩ p14 entry.running frame
    (show (program s.pc c).evalInst instructions[14]! (truncatedNS c s sample) = calculated c s sample from
      Discv5.Action.ARM64.add_gpr s.pc (truncatedNS c s sample) .x0 .x0 (.gpr 10)) rfl
  exact load.append (scale.append (product.append (low.append (high.append (quotient.append sum)))))

theorem millis_reference (sample : Timespec) :
    millis sample = Discv5.ShellNow.reference (.time sample) := by
  have fit : sample.nanoseconds.toNat / 1000000 < 2^64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) sample.nanoseconds.isLt
  have div : sample.nanoseconds / (1000000 : Address) = BitVec.ofNat 64 (sample.nanoseconds.toNat / 1000000) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_udiv]
    change sample.nanoseconds.toNat / 1000000 = (BitVec.ofNat 64 (sample.nanoseconds.toNat / 1000000)).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  unfold millis Discv5.ShellNow.reference
  rw [div]
  simp only [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

end Discv5.ShellNow.ARM64.Linux
