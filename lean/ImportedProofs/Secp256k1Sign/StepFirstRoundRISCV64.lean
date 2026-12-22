import ImportedProofs.Secp256k1Sign.StepPublishRISCV64
import ImportedProofs.Secp256k1Sign.StepDispatchFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}


open AES128GHASH.RV64 (octets)

variable {u : CPU}

/-- At the first loop test, the queue header, clock and key implement the reference start. -/
structure FirstRound (base : Word) (s : CPU) (i : Input) (es : List Event) : Prop where
  pc : s.pc = base+444
  prepared : Discv5.Step.prepare i = some (Discv5.Step.start i es)
  stored : Initialized (s.mem) (s.reg 9) (s.reg 20) (s.reg 21) i es
  stream : Cursor s.mem.read8 (s.reg 22) (s.reg 23) i.events 0 i.count es

theorem Queued.begin (q : Queued base t u) (f : ScanFrame P s t)
    (ok : i.check = .ready es)
    (size : (actionSize s).toNat = i.capacity)
    (capacity : ∀ j < 8, P (s.reg 21 + BitVec.ofNat 64 j))
    (clock : ClockWords (t.mem) (s.reg 9) (s.reg 20) (s.reg 21) (Discv5.Step.start i es).now)
    (digest : octets (t.mem) (s.reg 9+112) 32 = (Discv5.Step.start i es).key.toList)
    (src : Restart (s.mem) (s.reg 19) (s.reg 23) i es)
    (keep : ∀ p, StreamBytes (s.mem) (s.reg 19) i.count p → P p)
    (sep : QueueSpace (s.reg 9) (s.reg 20) (s.reg 21))
    (apart : ∀ p, Within (firstEvent (t.mem) (t.reg 19)) i.count p → ¬Within (t.reg 21+8) 16 p) :
    FirstRound base u i es := by
  refine ⟨q.pc,by rw [Discv5.Step.prepare,ok],?_,q.dispatch (f.restart src keep) apart⟩
  have count := f.actions_eq capacity
  unfold actionSize at count
  rw [f.actions] at count
  rw [q.node,q.args 20 (by decide) (by decide),q.args 21 (by decide) (by decide),q.memory,
    f.node,f.scratch,f.actions]
  exact initialized clock digest (by rw [count];exact size) sep

end Discv5.Step.RISCV64
