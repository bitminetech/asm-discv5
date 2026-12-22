import ImportedProofs.Secp256k1Sign.StepPublishX86_64
import ImportedProofs.Secp256k1Sign.StepDispatchFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}


open AES128GHASH.RV64 (octets)

variable {u : Cpu}

/-- At the first loop test, the queue header, clock and key implement the reference start. -/
structure FirstRound (base : Word) (s : Cpu) (i : Input) (es : List Event) : Prop where
  pc : s.rip = base+610
  prepared : Discv5.Step.prepare i = some (Discv5.Step.start i es)
  stored : Initialized (byteView s.mem) (s.regs.rbx) (s.regs.r13) (s.regs.r14) i es
  stream : Cursor s.mem.read (position s) (limit s) i.events 0 i.count es

theorem Queued.begin (q : Queued base t u) (f : ScanFrame P s t)
    (ok : i.check = .ready es)
    (size : (actionSize s).toNat = i.capacity)
    (capacity : ∀ j < 8, P (s.regs.r14 + BitVec.ofNat 64 j))
    (clock : ClockWords (byteView t.mem) (s.regs.rbx) (s.regs.r13) (s.regs.r14) (Discv5.Step.start i es).now)
    (digest : octets (byteView t.mem) (s.regs.rbx+112) 32 = (Discv5.Step.start i es).key.toList)
    (src : Restart (byteView s.mem) (s.regs.r12) (limit s) i es)
    (keep : ∀ p, StreamBytes (byteView s.mem) (s.regs.r12) i.count p → P p)
    (sep : QueueSpace (s.regs.rbx) (s.regs.r13) (s.regs.r14))
    (apart : ∀ p, Within (firstEvent (byteView t.mem) (t.regs.r12)) i.count p → ¬Within (t.regs.r14+8) 16 p)
    (slot : ∀ j < 8, P (s.regs.rsp + BitVec.ofNat 64 j))
    (save : ∀ p, Within t.regs.rsp 8 p → ¬Within (t.regs.r14+8) 16 p) :
    FirstRound base u i es := by
  refine ⟨q.pc,by rw [Discv5.Step.prepare,ok],?_,q.dispatch (f.restart src keep slot) apart save⟩
  have count := f.actions_eq capacity
  unfold actionSize at count
  rw [f.actions] at count
  have node : u.regs.rbx = t.regs.rbx := by rw [q.regs];rfl
  have work : u.regs.r13 = t.regs.r13 := by rw [q.regs];rfl
  have action : u.regs.r14 = t.regs.r14 := by rw [q.regs];rfl
  rw [node,work,action,q.memory,f.node,f.scratch,f.actions]
  exact initialized clock digest (by rw [← byteView_read64,count];exact size) sep

end Discv5.Step.X86_64
