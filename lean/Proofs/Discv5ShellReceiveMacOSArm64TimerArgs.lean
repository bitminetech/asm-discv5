import Proofs.Discv5ShellReceiveMacOSArm64TimerChanges

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

def arg (s : State) (n : Nat) :=
  let v := (s.writeReg .W32 .x0 ((s.mem.read32 (s.sp+208)).zeroExtend 64)).advancePC
  let changes := (v.writeReg64 .x1 (s.sp+64)).advancePC
  let count := (changes.writeReg32 .x2 1).advancePC
  let events := (count.writeReg64 (.gpr 3) (s.sp+112)).advancePC
  let limit := (events.writeReg32 (.gpr 4) 1).advancePC
  let flags := (limit.writeReg32 (.gpr 5) 1).advancePC
  match n with
  | 0 => s
  | 1 => v
  | 2 => changes
  | 3 => count
  | 4 => events
  | 5 => limit
  | 6 => flags
  | _ => (flags.writeReg64 (.gpr 6) 0).advancePC

def argInstr (i : Fin 7) := registerInstructions[10+i.val]'(by
  have h : registerInstructions.length = 17 := rfl
  have := i.isLt
  omega)

theorem arg_cases (i : Fin 7) : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨
    i.val = 4 ∨ i.val = 5 ∨ i.val = 6 := by have := i.isLt; omega

theorem arg_code : ∀ i : Fin 7,
    decode (Linked.words[70+i.val]'(by rw [Linked.length]; have := i.isLt; omega)) =
      some (argInstr i) := by decide +kernel

theorem arg_block (x : WritePoint c s 70) (read : s.mem.canRead (c.sp+208) 4 = true) :
    Block c.base 70 7 (arg s) argInstr := by
  have h := x.active
  refine ⟨by decide,x.pc,h.live,?_,arg_code,?_,?_⟩
  · rintro ⟨n,hn⟩
    rcases arg_cases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.loans.idle.image
  · rintro ⟨n,hn⟩
    rcases arg_cases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact localLoad32 c.base s .x0 208 h.aligned (by rw [h.stack]; exact read)
    · exact addImmediate c.base (arg s 1) .x1 .sp 64
    · rfl
    · exact addImmediate c.base (arg s 3) (.gpr 3) .sp 112
    · rfl
    · rfl
    · rfl
  · rintro ⟨n,hn⟩
    rcases arg_cases ⟨n,hn⟩ with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

def timerRequest (c : Context) (fd : BitVec 32) : Request :=
  .common (.timer (UInt32.ofBitVec fd) (c.sp+64) 1 (c.sp+112) 1 1 0)

theorem timer_request (h : Active c s) :
    request (.common .armQueue) (arg s 7) = timerRequest c (s.mem.read32 (c.sp+208)) := by
  unfold timerRequest
  rw [← h.stack]
  have trim (w : BitVec 32) :
      (((w.zeroExtend 64).truncate 32).zeroExtend 64).truncate 32 = w := by
    simp [BitVec.truncate,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
  exact congrArg (fun fd => Request.common (.timer (UInt32.ofBitVec fd) (s.sp+64) 1
    (s.sp+112) 1 1 0)) (trim _)

theorem prepare (a : Area c) (x : WritePoint c s 60)
    (read : s.mem.canRead (c.sp+208) 4 = true) :
    ∃ trace t, Segment c.base c.stop s trace t ∧ trace.length = 17 ∧ WritePoint c t 77 ∧
      request (.common .armQueue) t = timerRequest c (s.mem.read32 (c.sp+208)) ∧
      t.mem = timerRecord s.mem c.sp (s.readReg64 (.gpr 24)) ∧ SavedFrame s t ∧ Kept s t := by
  obtain ⟨front,n,run,y,mem,args,tick⟩ := write_record a x
  let u := timerPairs (timerFFlags s)
  have access : u.mem.canRead (c.sp+208) 4 = true := by
    rw [show u.mem = _ from mem]
    exact (record_changes ..).readable _ _ read
  obtain ⟨tail,k,last,pc,live⟩ := (arg_block y access).run y.active.loans.idle.outside 7 (by decide)
  have frame : Frame u (arg u 7) := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,arg u 7,run.append last,?_,⟨y.active.keep frame live,pc,y.write⟩,
    ?_,mem,saved_trans (record_saved x.active y.active _ mem) frame.saved,args.trans frame.args⟩
  · simp [n,k]
  · rw [timer_request y.active,mem,record_fd]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
