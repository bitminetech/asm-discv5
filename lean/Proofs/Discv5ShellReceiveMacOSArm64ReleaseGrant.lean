import Proofs.Discv5ShellReceiveMacOSArm64ReleaseFrame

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

open Now (savedBase)
open Discv5.ENREndpoint.ARM64 (canRead_slice)

variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {abi : SetupABI}
    {r : QueueOutput} {tr : Trace} {q : Queue}

theorem Setup.write (h : Setup s api exports process samples due old abi r tr u t)
    (p : Address) (n : Nat) : t.mem.canWrite p n = s.mem.canWrite p n := by
  rw [h.callable.memory,(link_changes ..).writable,(stored_changes ..).writable,
    (wait_changes process h.entry.atWait).writable]

theorem Setup.release (h : Setup s api exports process samples due old abi r tr u t)
    (layout : HeadLayout s exports process q) (opened : r.opened q)
    (frame : s.mem.canRead (savedBase s) 272 = true) :
    ReleaseSpace (context s exports process) t.mem old q := by
  have read (off n : Nat) (fit : off+n ≤ 272) :=
    h.read (canRead_slice s.mem (savedBase s) off n 272 fit frame)
  have linked := h.callable.linked
  have area := layout.area
  have prior := (layout.keep h.entry.atWait).2
  refine ⟨⟨linked.owner,read 256 8 (by decide),read 248 8 (by decide),
    (h.write _ _).trans area.writable,area.space⟩,
    ⟨read 208 4 (by decide),read 264 8 (by decide),linked.bitmap⟩,area.apart,?_,
    read 224 4 (by decide),h.callable.mode,?_,linked.prior.trans prior,linked.head.trans layout.handler⟩
  · intro i hi j hj eq
    exact area.separate i hi (.inr ⟨j,hj,eq.symm⟩)
  · refine h.callable.descriptor.trans ?_
    rw [← opened.1]
    simp [pollWord,BitVec.zeroExtend,BitVec.truncate,BitVec.setWidth_setWidth_of_le]

theorem RegistrationRun.release {v : State} {reg : Registration samples.origin due}
    {result : RegisterOutput reg} {choice : ABICompletion}
    (run : RegistrationRun s api exports process samples due old abi r reg result choice tr u t v)
    (e : TimerLoans s api exports process) (layout : HeadLayout s exports process q)
    (opened : r.opened q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (mem : v.mem = registerMemory (context s exports process)
      (timerRecord t.mem (savedBase s) (t.readReg64 (.gpr 24))) reg) :
    ReleaseSpace (context s exports process) v.mem old q := by
  obtain ⟨_,_,_,setup,_⟩ := run.setup
  rw [mem]
  exact (setup.release layout opened frame).preserve e.area
    ((record_work _ _ _).trans (register_work _ _ reg))

end Timer

end Discv5.ShellReceive.MacOS.ARM64
