import Proofs.Discv5ShellReceiveMacOSArm64HandlerRecord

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


structure Handler (c : Context) (m : Memory) (q : Queue) (p : Address) : Prop where
  record : HandlerRecord c m
  location : q.handler.toBitVec = c.sp+232
  head : m.read64 (c.process.thread+8) = q.handler.toBitVec
  readHead : m.canRead (c.process.thread+8) 8 = true
  writeHead : m.canWrite (c.process.thread+8) 8 = true
  readPrev : m.canRead (c.sp+248) 8 = true
  previous : m.read64 (c.sp+248) = q.previousHandler.toBitVec
  readFd : m.canRead (c.sp+208) 4 = true
  descriptor : m.read32 (c.sp+208) = timerFD q
  readSet : m.canRead (c.sp+264) 8 = true
  bitmap : m.read64 (c.sp+264) = p

theorem ReleaseSpace.handler (space : ReleaseSpace c m old q) (record : HandlerRecord c m)
    (location : atOffset c.sp 232 = q.handler.toBitVec)
    (head : m.canRead (c.process.thread+8) 8 = true) : Handler c m q 0 :=
  ⟨record,location.symm,space.current,head,space.pop.write,space.pop.readHead,space.previous,
    space.close.queue,space.fd,space.close.bitmap,space.close.empty⟩

theorem HeapSpace.handler (space : HeapSpace c m old q p) (record : HandlerRecord c m)
    (location : atOffset c.sp 232 = q.handler.toBitVec)
    (head : m.canRead (c.process.thread+8) 8 = true) : Handler c m q p :=
  ⟨record,location.symm,space.current,head,space.pop.write,space.pop.readHead,space.previous,
    space.close.queue,space.fd,space.close.bitmap,space.close.pointer⟩

/-- Pthread passes the two fields at its current head and supplies a callback stack.
Private runtime writes may change other bytes before the callback starts. -/
structure Dispatch (c : Context) (m : Memory) (s : State) : Prop where
  pc : s.pc = m.read64 (m.read64 (c.process.thread+8))
  arg : s.readReg64 .x0 = m.read64 (m.read64 (c.process.thread+8)+8)
  live : s.status = .Running
  aligned : s.spAligned = true
  scratch : Scratch c s.mem s.sp
  frame : ∀ a, Within c.sp 272 a → ¬Within (s.sp-16) 16 a
  thread : ∀ a, Within (c.process.thread+8) 8 a → ¬Within (s.sp-16) 16 a
  access : Access c s.mem
  effect : Changes (fun a => ¬Within c.sp 272 a ∧ ¬Within (c.process.thread+8) 8 a) m s.mem

theorem Dispatch.enter (d : Dispatch c m s) (h : Handler c m q p)
    (slide : (c.base - Linked.base) &&& 0xfff#64 = 0) :
    Cleanup.Entry c s ∧ s.pc = sitePC c.base 223 ∧ s.readReg64 .x0 = c.sp+208 := by
  refine ⟨⟨d.access.loans.idle.image,d.access.loans.imports,slide,d.access.loans.idle.outside,d.live⟩,?_,?_⟩
  · rw [d.pc,h.head,h.location,h.record.callback]; rfl
  · rw [d.arg,h.head,h.location,BitVec.add_assoc]; exact h.record.argument

theorem Dispatch.parcel (d : Dispatch c m s) (h : Handler c m q p)
    (arg : s.readReg64 .x0 = c.sp+208) :
    s.mem.canRead (s.readReg64 .x0+56) 8 = true ∧
    s.mem.canRead (s.readReg64 .x0) 4 = true ∧ Cleanup.bitmapWord s = p ∧
    Cleanup.descriptor s = timerFD q := by
  have addr : s.readReg64 .x0 + 56 = c.sp+264 := by rw [arg,BitVec.add_assoc];rfl
  have keep (off i : Nat) (fit : off+i < 272) :
      s.mem.cells (atOffset c.sp off + BitVec.ofNat 64 i) =
      m.cells (atOffset c.sp off + BitVec.ofNat 64 i) :=
    d.effect.cells _ (fun x => x.1 ⟨off+i,fit,by rw [BitVec.ofNat_add,← BitVec.add_assoc]⟩)
  rw [Cleanup.bitmapWord,Cleanup.descriptor,addr,arg]
  exact ⟨d.effect.readable _ _ h.readSet,d.effect.readable _ _ h.readFd,
    (same_word fun i hi => keep 264 i (by omega)).trans h.bitmap,
    (Discv5.ENREndpoint.ARM64.read32_same _ fun i hi => keep 208 i (by omega)).trans h.descriptor⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
