import Proofs.Discv5ShellReceiveMacOSX86HeapRelease

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


open Discv5.ShellReceive (Event)
variable {event : Event}

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}

variable {p x y : Val} {size : Nat}

variable {fd : Val} {bytes : Nat → BitVec 8}

variable {result : SelectCompletion due origin} {fdReady timerReady : Bool}

variable {owners : Val → Option Nat}


def bitmapBuffer (s : Cpu) (p : Val) (q : Queue) (identity : Nat) : SelectBuffer :=
  ⟨⟨p,bitmapBytes (socketWord s) q.fd.toBitVec⟩,identity⟩

structure Allocation (s : Cpu) (process : ProcessView) (q : Queue) (owners : Val → Option Nat) where
  ptr : Val
  identity : Nat
  available : ∀ a, (bitmapBuffer s ptr q identity).extent.Contains a → owners a = none
  space : SetSpace s process ptr (socketWord s) q.fd.toBitVec
  scratch : FreeSpace s process
  abi : SelectABI
  free : Cleanup.FreeABI

def Allocation.Restored (a : Allocation s process q owners) (old : CancelState)
    (table : DescriptorTable) (req : ReceiveRequest) :=
  let b := bitmapBuffer s a.ptr q a.identity
  let live := assign (Lifetime.installed table owners old q) b
  b.extent.Valid ∧ (∀ x, b.extent.Contains x → live.memoryOwner x = some a.identity) ∧
    (∀ x, ¬b.extent.Contains x → live.memoryOwner x = owners x) ∧
    Lifetime.Restores live table owners old q req.socket

theorem Allocation.lifetime (a : Allocation s process q owners) (old : CancelState)
    (e : RetryLoans s exports process api rights req table q) :
    a.Restored old table req :=
  ⟨a.space.range,Lifetime.with_buffer old e.fresh e.owner a.available⟩

inductive SelectIdleResult : SelectCompletion due origin → Event → Prop where
  | error (e : UInt32) (ok : validError .macos e) : SelectIdleResult (.error e ok) (nativeIdle e)
  | elapsed (tick : Nat) (ordered : origin ≤ tick)
      (activated : due ≤ tick % MacOSAbsoluteClock.modulus) :
    SelectIdleResult (.queue tick ordered activated) (.idle 0)

inductive SelectIdle (s u : Cpu) (exports : String → Val) (process : ProcessView)
    (old : CancelState) (q : Queue) (a : Allocation s process q owners)
    (get : NativeVolatile) (abi : ReleaseABI) : List Access → Cpu → Prop where
  | syscall {front tail : List Access} {v out : Cpu}
      (read : LookupRun s u exports process Site.timerErrno get front v)
      (last : HeapIdle s v exports process old q a.ptr a.free abi tail out) :
      SelectIdle s u exports process old q a get abi (front ++ tail) out
  | direct {tr : List Access} {out : Cpu}
      (last : HeapIdle s u exports process old q a.ptr a.free abi tr out) :
      SelectIdle s u exports process old q a get abi tr out

theorem select_idle (e : RetryLoans s exports process api rights req table q)
    (a : Allocation s process q owners) (held : Held s process old q a.ptr u.mem)
    (clear : u.regs.r13 = 0) (finish : SelectIdleResult result event)
    (dest : SelectRoute s exports process u result) (get : NativeVolatile) (abi : ReleaseABI) :
    ∃ tr v, SelectIdle s u exports process old q a get abi tr v ∧ tr.length ≤ 42 ∧
      Restored s v ∧ EventImage s v event := by
  cases finish with
  | error err valid =>
    obtain ⟨site,empty,read⟩ := dest
    obtain ⟨front,w,call,k,point,mem,value,ready⟩ :=
      lookup site e.entry.layout e.entry.start.setup.receive Site.timerErrno 114
        (by decide +kernel) (by decide +kernel) err read get
    have keep : Held s process old q a.ptr w.mem := by
      rw [mem];exact held.keep ((QueueFrame.refl _ _ _).push e.entry.layout 590)
    obtain ⟨tail,v,last,n,back,image⟩ := heap_idle e.entry e.set.toCleanupTargets a.scratch
      a.space.nonnull a.free point keep abi (ready.trans empty) err value
    exact ⟨_,v,.syscall call last,by simp [k,n],back,image⟩
  | elapsed =>
    obtain ⟨site,empty⟩ := dest
    obtain ⟨tr,v,last,n,back,image⟩ := heap_idle e.entry e.set.toCleanupTargets a.scratch
      a.space.nonnull a.free site held abi empty 0 clear
    exact ⟨tr,v,.direct last,by omega,back,image⟩

def SelectedIdle (s : Cpu) (exports : String → Val) (process : ProcessView) (api : Val)
    (r : Fallback c due q) (a : Allocation s process q owners) (out : SelectOutput result)
    (tr : Trace) (v : Cpu) :=
  ∃ front tail w, tr.timed = front ++ tail ∧
    ThroughSelect s exports process api r a.ptr a.abi out {tr with timed := front} w ∧
    SelectIdle s w exports process r.old q a r.abi.lookup r.abi.release tail v

theorem selected_idle (e : RetryLoans s exports process api rights req table q)
    (mode : waitPlan s c = .timer due) (r : Fallback c due q) (a : Allocation s process q owners)
    {result : SelectCompletion due c.value.toNat} (out : SelectOutput result)
    (finish : SelectIdleResult result event) :
    ∃ tr v, SelectedIdle s exports process api r a out tr v ∧ tr.length ≤ 171 ∧
      ClockGranted s api rights tr.clock ∧ Restored s v ∧ EventImage s v event ∧
      Completion req (waitPlan s c) c.value.toNat event ∧ Armed r.old table q due ∧
      r.reg.timer.Due due ∧ r.reg.timer.ActivationValid c.value.toNat ∧ a.Restored r.old table req := by
  obtain ⟨front,w,run,n,grant,held,err,route,owns,time,valid⟩ := through_select e mode r a.space a.abi out
  obtain ⟨tail,v,body,k,back,image⟩ := select_idle e a held err finish route r.abi.lookup r.abi.release
  refine ⟨{front with timed := front.timed ++ tail},v,⟨front.timed,tail,w,rfl,run,body⟩,?_,
    grant,back,image,?_,owns,time,valid,a.lifetime r.old e⟩
  · simp only [Trace.length,List.length_append] at *;omega
  · cases finish with
    | error code good => exact .selectError due mode code good
    | elapsed tick ordered activated => exact .timerElapsed due tick mode ordered activated

end Timer

end Discv5.ShellReceive.MacOS.X86_64
