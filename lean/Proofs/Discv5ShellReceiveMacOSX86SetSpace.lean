import Proofs.Discv5ShellReceiveMacOSX86AllocateArgs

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


structure Protect (s : Cpu) (exports : String → Val) (m n : Mem) : Prop where
  stable : Stable s exports m → Stable s exports n
  descriptor : ∀ i < 8, n.read (s.regs.rdi+BitVec.ofNat 64 i) = m.read (s.regs.rdi+BitVec.ofNat 64 i)

theorem Protect.trans (f : Protect s exports m n) (g : Protect s exports n o) : Protect s exports m o :=
  ⟨g.stable ∘ f.stable,fun i hi => (g.descriptor i hi).trans (f.descriptor i hi)⟩

theorem Protect.frame (a : Layout s process) (d : Preserves s process m n) : Protect s exports m n :=
  ⟨fun h => h.preserved a.protectedArea d,fun i hi => d _ (a.socket i hi)⟩

theorem Protect.context (d : Protect s exports u.mem v.mem) (h : Context s exports u)
    (active : v.ms = none) (forward : v.flags.df = u.flags.df) (stack : v.regs.rsp = u.regs.rsp)
    (socket : v.regs.rbx = u.regs.rbx) (event : v.regs.r12 = u.regs.r12) :
    Context s exports v := by
  refine ⟨active,forward.trans h.forward,d.stable h.stable,stack.trans h.stack,
    socket.trans h.socket,event.trans h.event,?_⟩
  rw [socket]
  refine Eq.trans (read_word_unchanged _ ?_) h.descriptor
  rw [h.socket];exact d.descriptor

theorem protected_call (h : At s exports u pc) (a : Layout s process) (site : Site pc op)
    (arg : NativeRequest) (args : stackRequest op u = arg) (abi : NativeVolatile)
    (reply : Return) (frame : Protect s exports u.mem reply.memory) :
    ∃ tr v, Invocation s exports site u arg abi reply tr v ∧ tr.length = 2 ∧ Returned s exports u v pc reply := by
  obtain ⟨dest,stack,live,val,mem,bx,bp,event,err,count,tick,df⟩ :=
    service_return site.member site.normal (h.loans a site) abi reply
  have d : Protect s exports u.mem (resume (serviceState site.image exports u) abi reply).mem := by
    rw [mem];exact frame
  have kept := d.context h.toContext live df stack bx event
  exact ⟨_,_,⟨enter h a site arg args,rfl⟩,rfl,⟨⟨kept,dest.trans (site.link s)⟩,val,mem,bp,err,count,tick⟩⟩

def bitmapBytes (x y : Val) := 4 * selectWords x.toNat y.toNat

structure SetSpace (s : Cpu) (process : ProcessView) (p x y : Val) : Prop where
  nonnull : p ≠ 0
  range : p.toNat + bitmapBytes x y ≤ 2^64
  canonicalByte : ∀ i < bitmapBytes x y, canonical (p+BitVec.ofNat 64 i) = true
  safe : Excludes s (fun z => ApartBytes p z (bitmapBytes x y))
  socket : ∀ i < 8, ApartBytes p (s.regs.rdi+BitVec.ofNat 64 i) (bitmapBytes x y)
  frame : ∀ i < 216, ApartBytes p (sp s+BitVec.ofNat 64 i) (bitmapBytes x y)
  head : ∀ i < 8, ApartBytes p (process.thread+8+BitVec.ofNat 64 i) (bitmapBytes x y)
  tls : ∀ i < 4, ApartBytes p (process.errnoAddress+BitVec.ofNat 64 i) (bitmapBytes x y)
  link : ∀ j < 3, ∀ i < 8,
    ApartBytes p (sp s-BitVec.ofNat 64 (8*(j+1))+BitVec.ofNat 64 i) (bitmapBytes x y)

def OnSet (p x y : Val) (m n : Mem) :=
  ∀ z, ApartBytes p z (bitmapBytes x y) → n.read z = m.read z

theorem OnSet.copy (p x y : Val) (f : Nat → BitVec 8) (m : Mem) :
    OnSet p x y m (copyOut p f (bitmapBytes x y) m) :=
  fun z sep => copy_outside m p f _ z sep

theorem SetSpace.protect (b : SetSpace s process p x y) (d : OnSet p x y m n) :
    Protect s exports m n :=
  ⟨fun h => h.preserved b.safe d,fun i hi => d _ (b.socket i hi)⟩

theorem SetSpace.field (b : SetSpace s process p x y) (d : OnSet p x y m n)
    (off len : Nat) (fit : off+len ≤ 216) : Field s off len m n := by
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact d _ (b.frame _ (by omega))

theorem SetSpace.queue (b : SetSpace s process p x y) (d : OnSet p x y m n) :
    QueueFrame s process m n :=
  ⟨fun i j _ hi => b.field d i j hi,read_word_unchanged _ fun i hi => d _ (b.head i hi)⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
