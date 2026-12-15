import Proofs.Discv5ShellReceiveMacOSArm64ClockMemory

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSWait (plan)
open Discv5.ShellReceive.MacOSAbsoluteClock (modulus)
open Now (ClockLayout savedBase stackBase FixedWord childState afterSaves ReturnedFrame)
open Discv5.ShellNow.ARM64.System (Returned result)

structure WaitLoans (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) : Prop where
  clock : ClockLayout s api
  live : s.status = .Running
  save : SaveSpace s.pc s
  ordinary : ErrorLoans s.pc (s.readReg64 .lr) exports process (savedBase s) (s.readReg64 .x2) s.mem
  frame : s.mem.canWrite (savedBase s) 272 = true
  space : WritableSpan s.pc (savedBase s) 272
  nested : WritableSpan s.pc (stackBase s) 64
  timebase : s.mem.canRead (savedBase s + 216) 8 = true
  deadline : s.mem.canRead (s.readReg64 .x1) 8 = true
  deadlineStable : FixedWord s (s.readReg64 .x1)
  socket : s.mem.canRead (s.readReg64 .x0) 8 = true
  socketStable : FixedWord s (s.readReg64 .x0)
  err : WritableSpan s.pc process.errnoAddress 4
  errSaved : ∀ j < 64, Apart (savedBase s + BitVec.ofNat 64 j) process.errnoAddress 4
  event : ∀ j < 64, Apart (savedBase s + BitVec.ofNat 64 j) (s.readReg64 .x2) 24
  slide : (s.pc - Linked.base) &&& 0xfff#64 = 0

theorem after_clock_loans {s t : State} {api : Address} {exports : String → Address}
    {process : ProcessView} (e : WaitLoans s api exports process)
    (stack : t.sp = savedBase s) (memory : t.mem = afterSaves s)
    (socket : t.readReg64 (.gpr 19) = s.readReg64 .x0)
    (due : t.readReg64 (.gpr 20) = s.readReg64 .x1)
    (event : t.readReg64 (.gpr 21) = s.readReg64 .x2) :
    ScaleLoans s.pc (s.readReg64 .lr) (s.readReg64 .x2) exports process t ∧
      PollSpace s.pc (s.readReg64 .lr) exports t process ∧
      currentDeadline t = s.mem.read64 (s.readReg64 .x1) ∧
      pollSocket t = s.mem.read64 (s.readReg64 .x0) := by
  have frame := Now.saved_loans e.ordinary (fun i hi => e.space i (by omega)) e.nested
  have align : t.spAligned = true := by
    apply Discv5.Bucket.ARM64.sp_aligned
    rw [stack]
    unfold savedBase
    rw [BitVec.toNat_sub]
    change ((2^64 - 272 + s.sp.toNat) % 2^64) % 16 = 0
    rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
    have := e.clock.aligned
    omega
  have low := Discv5.ENREndpoint.ARM64.canRead_slice _ _ 0 4 8 (by decide) e.timebase
  have high := Discv5.ENREndpoint.ARM64.canRead_slice _ _ 4 4 8 (by decide) e.timebase
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at low
  rw [BitVec.add_assoc] at high
  refine ⟨⟨?_,?_,?_,?_,?_,?_,align,e.slide⟩,
    ⟨?_,⟨?_,?_,?_,align⟩,e.err,?_,?_,e.slide⟩,?_,?_⟩
  · rw [stack,memory]; exact frame
  · rw [stack]; exact e.space.subspan 216 8 (by decide)
  · rw [memory,stack]
    apply Now.saved_writable
    exact Discv5.Action.ARM64.slice_write _ _ 272 216 8 e.frame (by decide)
  · rw [memory,stack]; exact Now.saved_readable _ _ _ low
  · rw [memory,stack]; exact Now.saved_readable _ _ _ high
  · rw [memory,due]; exact Now.saved_readable _ _ _ e.deadline
  · rw [stack,event,memory]; exact frame
  · rw [memory,socket]; exact Now.saved_readable _ _ _ e.socket
  · rw [memory,stack]
    apply Now.saved_writable
    exact Discv5.Action.ARM64.slice_write _ _ 272 200 8 e.frame (by decide)
  · rw [stack]; exact e.space.subspan 200 8 (by decide)
  · rw [stack]; exact e.errSaved
  · unfold EventApart; rw [stack,event]; exact e.event
  · unfold currentDeadline; rw [memory,due]; exact Now.saved_input e.deadlineStable
  · unfold pollSocket; rw [memory,socket]; exact Now.saved_input e.socketStable

end Discv5.ShellReceive.MacOS.ARM64
