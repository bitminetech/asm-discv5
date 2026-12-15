import Proofs.Discv5ShellReceiveMacOSX86SelectEnter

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


def selected (m : Mem) (p x y : Val) (fd timer : Bool) :=
  copyOut p (selectByte x.toNat y.toNat fd timer) (bitmapBytes x y) m

def selectedMem (process : ProcessView) (m : Mem) (p x y : Val) :
    SelectCompletion due origin → Mem
  | .error err _ => setErrno process m err
  | .socket timer => selected m p x y true timer
  | .queue .. => selected m p x y false true
  | .allocationError .. | .pending | .canceled => m

def selectCode : SelectCompletion due origin → Option (BitVec 32)
  | .error .. => some 0xffffffff
  | .socket timer => some (if timer then 2 else 1)
  | .queue .. => some 1
  | .allocationError .. | .pending | .canceled => none

structure SelectOutput (result : SelectCompletion due origin) where
  value : Val
  low : selectCode result = some (value.truncate 32)

def waitReply (s : Cpu) (process : ProcessView) (m : Mem) (p x y : Val)
    (out : SelectOutput result) : Return :=
  ⟨out.value,selectedMem process (pushed s 547 m) p x y result⟩

theorem wait_model (s : Cpu) (process : ProcessView) (m : Mem) (p x y : Val)
    (out : SelectOutput result) :
    ∃ canonical, selectReturn process (pushed s 547 m) p x.toNat y.toNat result = some canonical ∧
      (waitReply s process m p x y out).memory = canonical.memory ∧
      (waitReply s process m p x y out).value.truncate 32 = canonical.value.truncate 32 := by
  have word := out.low
  cases result with
  | pending | canceled | allocationError => cases word
  | error | queue => exact ⟨_,rfl,rfl,(Option.some.inj word).symm⟩
  | socket timer => cases timer <;> exact ⟨_,rfl,rfl,(Option.some.inj word).symm⟩

structure AfterSet (s : Cpu) (process : ProcessView) (old : CancelState) (q : Queue)
    (p x : Val) (m : Mem) : Prop where
  queue : Held s process old q p m
  socket : m.readSize .d (sp s+152) = x

theorem selected_frame (a : Layout s process) (b : SetSpace s process p x q.fd.toBitVec)
    (ready : ReadySet s process old q p x m) (result : SelectCompletion due origin) :
    let n := selectedMem process (pushed s 547 m) p x q.fd.toBitVec result
    Protect s exports m n ∧ AfterSet s process old q p x n := by
  have pushedFrame : Protect s exports m (pushed s 547 m) := Protect.frame a (pushed_frame _ _ _ _)
  have h := ready.push a b 547
  have copy (fd timer : Bool) :
      let n := selected (pushed s 547 m) p x q.fd.toBitVec fd timer
      Protect s exports m n ∧ AfterSet s process old q p x n := by
    have d := OnSet.copy p x q.fd.toBitVec (selectByte x.toNat q.fd.toBitVec.toNat fd timer) (pushed s 547 m)
    exact ⟨pushedFrame.trans (b.protect d),h.queue.keep (b.queue d),
      (b.field d 152 4 (by decide)).dword.trans h.socket⟩
  cases result with
  | pending | canceled | allocationError => exact ⟨pushedFrame,h.queue,h.socket⟩
  | error err _ =>
    have f := ((Delta.refl s process m).push a 547).errno a err
    have d := ((Field.refl s 152 4 m).push 547 (by decide)).errno a err (by decide)
    exact ⟨Protect.frame a f.outside,ready.queue.keep f.queue,d.dword.trans ready.socket⟩
  | socket timer => exact copy true timer
  | queue => exact copy false true

end Timer

end Discv5.ShellReceive.MacOS.X86_64
