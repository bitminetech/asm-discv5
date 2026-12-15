import Proofs.Discv5ShellReceiveMacOSArm64WaitChoice

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

def pollSocket (s : State) : Address := s.mem.read64 (s.readReg64 (.gpr 19))

def recordState (s : State) (i : Nat) : State :=
  let v := (s.writeReg64 (.gpr 9) (pollSocket s)).advancePC
  let w := (v.setMem (s.mem.write32 (s.sp + 200) ((pollSocket s).truncate 32))).advancePC
  let x := (w.writeReg32 (.gpr 9) 1).advancePC
  let y := (x.setMem (w.mem.write32 (s.sp + 204) 1)).advancePC
  let z := (y.writeReg64 .x0 (s.sp + 200)).advancePC
  match i with
  | 0 => s
  | 1 => v
  | 2 => w
  | 3 => x
  | 4 => y
  | 5 => z
  | _ => (z.writeReg32 .x1 1).advancePC

def recordIns (i : Fin 6) : Instr :=
  match i.val with
  | 0 => .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 0)
  | 1 => .str .W32 (.gpr 9) (.Offset .sp 200)
  | 2 => .moveWide .W32 .MOVZ (.gpr 9) 1 0
  | 3 => .str .W32 (.gpr 9) (.Offset .sp 204)
  | 4 => .addSubImm .W64 .ADD .x0 .sp 200 false
  | _ => .moveWide .W32 .MOVZ .x1 1 0

structure RecordLoans (base : Address) (s : State) : Prop where
  read : s.mem.canRead (s.readReg64 (.gpr 19)) 8 = true
  write : s.mem.canWrite (s.sp + 200) 8 = true
  space : WritableSpan base (s.sp + 200) 8
  aligned : s.spAligned = true

theorem single_record_block {base stop event : Address} {s : State} {exports : String → Address}
    {process : ProcessView}
    (h : ErrorLoans base stop exports process s.sp event s.mem) (loans : RecordLoans base s)
    (pc : s.pc = sitePC base 169) (live : s.status = .Running) :
    Block base 169 6 (recordState s) recordIns := by
  have first : WritableSpan base (s.sp + 200) 4 := fun i hi => loans.space i (by omega)
  have last : WritableSpan base (s.sp + 204) 4 := by
    have p := loans.space.subspan 4 4 (by decide)
    rw [BitVec.add_assoc] at p
    exact p
  have left := h.word first ((pollSocket s).truncate 32)
  have both := left.word last 1
  have low : s.mem.canWrite (s.sp + 200) 4 = true := by
    have p := Discv5.Action.ARM64.slice_write _ _ 8 0 4 loans.write (by decide)
    simpa using p
  have high : (recordState s 3).mem.canWrite (s.sp + 204) 4 = true := by
    have p := Discv5.Action.ARM64.slice_write _ _ 8 4 4 loans.write (by decide)
    rw [BitVec.add_assoc] at p
    exact (setTimerField_writable s .W32 200 (pollSocket s) (s.sp + 204) 4).trans p
  have block : Block base 169 6 (recordState s) recordIns := by
    refine ⟨by rw [Linked.length]; decide, pc, live, ?_, ?_, ?_, ?_⟩
    · rintro ⟨n,h'⟩
      rcases sixCases ⟨n,h'⟩ with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h.idle.image
      · exact h.idle.image
      · exact left.idle.image
      · exact left.idle.image
      · exact both.idle.image
      · exact both.idle.image
    · decide +kernel
    · rintro ⟨n,h'⟩
      rcases sixCases ⟨n,h'⟩ with rfl | rfl | rfl | rfl | rfl | rfl
      · change (if !(s.mem.canRead (s.readReg64 (.gpr 19) + 0#64) 8) then _ else _) = _
        rw [BitVec.add_zero, loans.read]
        change (s.writeReg64 (.gpr 9) (s.mem.read64 (s.readReg64 (.gpr 19) + 0#64))).advancePC = _
        rw [BitVec.add_zero]
        rfl
      · exact localStore base (recordState s 1) .W32 (.gpr 9) 200 loans.aligned low
      · rfl
      · exact localStore base (recordState s 3) .W32 (.gpr 9) 204 loans.aligned high
      · exact addImmediate base (recordState s 4) .x0 .sp 200
      · rfl
    · rintro ⟨n,h'⟩
      rcases sixCases ⟨n,h'⟩ with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩
  exact block

theorem single_record {base stop event : Address} {s : State} {exports : String → Address}
    {process : ProcessView}
    (h : ErrorLoans base stop exports process s.sp event s.mem) (loans : RecordLoans base s)
    (pc : s.pc = sitePC base 169) (live : s.status = .Running) :
    let t := recordState s 6
    ∃ trace, trace.length = 6 ∧ Segment base stop s trace t ∧ t.pc = sitePC base 175 ∧
      t.status = .Running ∧ t.sp = s.sp ∧ Kept s t ∧
      ErrorLoans base stop exports process s.sp event t.mem ∧
      t.readReg64 .x0 = s.sp + 200 ∧ t.readReg64 .x1 = 1 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
      t.mem.read32 (s.sp + 200) = (pollSocket s).truncate 32 ∧ t.mem.read32 (s.sp + 204) = 1 := by
  have first : WritableSpan base (s.sp + 200) 4 := fun i hi => loans.space i (by omega)
  have last : WritableSpan base (s.sp + 204) 4 := by
    have p := loans.space.subspan 4 4 (by decide)
    rw [BitVec.add_assoc] at p
    exact p
  have left := h.word first ((pollSocket s).truncate 32)
  have both := left.word last 1
  have block := single_record_block h loans pc live
  obtain ⟨tr,len,run,site,active⟩ := block.run h.idle.outside 6 (by decide)
  refine ⟨tr,len,run,site,active,rfl,⟨rfl,rfl,rfl⟩,both,rfl,rfl,rfl,?_,?_⟩
  · let a := s.sp + 200
    have unchanged (m : Memory) : (m.write32 (a + 4) 1).read32 a = m.read32 a := by
      simp [Memory.write32, Memory.read32, Memory.read8, Memory.write8,
        BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_right_inj]
    change ((s.mem.write32 a ((pollSocket s).truncate 32)).write32 (s.sp + 204) 1).read32 a = _
    have address : s.sp + 204 = a + 4 := by unfold a; rw [BitVec.add_assoc]; rfl
    rw [address, unchanged, read_errno_write]
  · exact read_errno_write _ _ _

end Discv5.ShellReceive.MacOS.ARM64
