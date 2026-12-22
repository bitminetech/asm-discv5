import ImportedProofs.Secp256k1Sign.StepPublishARM64
import ImportedProofs.Secp256k1Sign.StepDispatchFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}


open AES128GHASH.RV64 (octets)

variable {u : State}

/-- At the first loop test, the queue header, clock and key implement the reference start. -/
structure FirstRound (base : Word) (s : State) (i : Input) (es : List Event) : Prop where
  pc : s.pc = base+560
  prepared : Discv5.Step.prepare i = some (Discv5.Step.start i es)
  stored : Initialized (s.mem) (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) i es
  stream : Cursor s.mem.read8 (position s) (limit s) i.events 0 i.count es

theorem Queued.begin (q : Queued base t u) (f : ScanFrame P s t)
    (ok : i.check = .ready es)
    (size : (actionSize s).toNat = i.capacity)
    (capacity : ∀ j < 8, P (s.readReg64 (.gpr 23) + BitVec.ofNat 64 j))
    (clock : ClockWords (t.mem) (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)) (Discv5.Step.start i es).now)
    (digest : octets (t.mem) (s.readReg64 .x19+112) 32 = (Discv5.Step.start i es).key.toList)
    (src : Restart (s.mem) (s.readReg64 .x21) (limit s) i es)
    (keep : ∀ p, StreamBytes (s.mem) (s.readReg64 .x21) i.count p → P p)
    (sep : QueueSpace (s.readReg64 .x19) (s.readReg64 (.gpr 22)) (s.readReg64 (.gpr 23)))
    (apart : ∀ p, Within (firstEvent (t.mem) (t.readReg64 .x21)) i.count p → ¬Within (t.readReg64 (.gpr 23)+8) 16 p) :
    FirstRound base u i es := by
  refine ⟨q.pc,by rw [Discv5.Step.prepare,ok],?_,q.dispatch (f.restart src keep) apart⟩
  have count := f.actions_eq capacity
  unfold actionSize at count
  rw [f.actions] at count
  have node : u.readReg64 .x19 = s.readReg64 .x19 :=
    (q.args 19 (by decide) (by decide)).trans f.node
  rw [node,q.args 22 (by decide) (by decide),q.args 23 (by decide) (by decide),q.memory,
    f.scratch,f.actions]
  exact initialized clock digest (by rw [count];exact size) sep

end Discv5.Step.ARM64
