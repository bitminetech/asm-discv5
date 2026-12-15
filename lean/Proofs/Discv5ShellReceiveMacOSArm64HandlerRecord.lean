import Proofs.Discv5ShellReceiveMacOSArm64SelectedReceive
import Proofs.Discv5ShellReceiveMacOSSelectLifetime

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

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Cleanup (FreeClose FreeABI Scratch CloseResult closeWrites)


open Now (stackBase)
variable {table : DescriptorTable} {f : Fallback samples due q}
    {completion : SelectCompletion due samples.origin} {out : SelectOutput completion} {tr : Trace}


/-- Both words read by pthread when invoking the installed cleanup routine. -/
structure HandlerRecord (c : Context) (m : Memory) : Prop where
  readFn : m.canRead (c.sp+232) 8 = true
  readArg : m.canRead (c.sp+240) 8 = true
  callback : m.read64 (c.sp+232) = LocalCall.target c.base .cleanup
  argument : m.read64 (c.sp+240) = c.sp+208

theorem Setup.record {setup : SetupABI} (h : Setup s api exports process samples due old setup r tr u t)
    (frame : s.mem.canRead (savedBase s) 272 = true) :
    HandlerRecord (context s exports process) t.mem :=
  ⟨h.read (canRead_slice _ _ 232 8 _ (by decide) frame),
   h.read (canRead_slice _ _ 240 8 _ (by decide) frame),
   h.callable.linked.callback,h.callable.linked.argument⟩

theorem HandlerRecord.work (h : HandlerRecord c m) (a : Area c) (d : Changes (working c) m n) :
    HandlerRecord c n :=
  ⟨d.readable _ _ h.readFn,d.readable _ _ h.readArg,
    (working_stack a d 232 (by decide)).trans h.callback,
    (working_stack a d 240 (by decide)).trans h.argument⟩

theorem HandlerRecord.allocate (h : HandlerRecord c m) (a : Area c) (space : SetSpace c m p x y)
    (d : Changes (setWrites c p x y) m n) : HandlerRecord c n :=
  ⟨d.readable _ _ h.readFn,d.readable _ _ h.readArg,
    (set_frame64 a space d 232 (by decide)).trans h.callback,
    (set_frame64 a space d 240 (by decide)).trans h.argument⟩

theorem ThroughPoll.record {reg : Registration samples.origin due} {result : RegisterOutput reg}
    {wait : ABICompletion} {response : PairPollResult due samples.origin} {reply : PairOutput response}
    (run : ThroughPoll s api exports process samples due old abi r reg result wait response reply tr t)
    (a : Area (context s exports process)) (frame : s.mem.canRead (savedBase s) 272 = true) :
    HandlerRecord (context s exports process) t.mem := by
  obtain ⟨_,_,_,_,_,_,regRun,_,_,_,delta⟩ := run.run
  obtain ⟨_,_,_,setup,_⟩ := regRun.setup
  exact (setup.record frame).work a delta

def bitmapBuffer (p : Address) (req : ReceiveRequest) (q : Queue) (identity : Nat) : SelectBuffer :=
  ⟨⟨p,bitmapBytes (readFD req) (timerFD q)⟩,identity⟩

theorem SelectLoans.lifetime (e : SelectLoans s api exports process req table q p)
    (old : CancelState) (owners : Address → Option Nat) (identity : Nat)
    (free : ∀ a, (bitmapBuffer p req q identity).extent.Contains a → owners a = none) :
    let b := bitmapBuffer p req q identity
    let active := assign (Lifetime.installed table owners old q) b
    b.extent.Valid ∧ (∀ a, b.extent.Contains a → active.memoryOwner a = some identity) ∧
    (∀ a, ¬b.extent.Contains a → active.memoryOwner a = owners a) ∧
    Lifetime.Restores active table owners old q req.socket :=
  ⟨e.allocation.range,Lifetime.with_buffer old e.fresh e.owner free⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
