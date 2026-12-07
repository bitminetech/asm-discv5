import Models.Discv5RequestMessageRISCV64Replay

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr view)

def Completed (base : Address) (s t : Machine) (trace : List Access) : Prop :=
  Replay base (link s) s trace t ∧ t.regs.get? .PC = some (link s)

def Granted (p : Placement) (s : Machine) (base : Address) (e : Access) : Prop :=
  inRegion (code base) e.pc ∧
  (∀ f ∈ e.granules, ∀ i < f.2,
    let addr := f.1 + BitVec.ofNat 64 i
    inRegion (code base) addr ∧ p.executable addr ∧ p.ordinary (p.physical addr)) ∧
  (∀ a width, e.read = some (a, width) → ∀ i < width,
    let addr := a + BitVec.ofNat 64 i
    inRegion (inputs p s ++ owned s) addr ∧ p.readable addr ∧ p.ordinary (p.physical addr)) ∧
  (∀ a width, e.write = some (a, width) → ∀ i < width,
    let addr := a + BitVec.ofNat 64 i
    inRegion (owned s) addr ∧ p.writable addr ∧ p.ordinary (p.physical addr))

def Independent (p : Placement) (s : Machine) (base peer : Address) : Prop :=
  p.ordinary peer ∧
  ∀ virtual, inRegion ((code base ++ inputs p s) ++ owned s) virtual → p.physical virtual ≠ peer

def PeerWrites (p : Placement) (s : Machine) (base : Address) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, Independent p s base w.1

def applyWrites (s : Machine) (writes : List (Address × BitVec 8)) : Machine :=
  writes.foldl (fun m w => StoreBE.RISCV64.patchRAM m w.1 w.2) s

/-- Request type and scalar lengths are public. The configured mapping, pointers,
stack, and continuation are public. Identifier contents are disclosed only by the
encoded message; temporary and volatile locations are private scratch. -/
structure SamePublic (p : Placement) (a b : Machine) : Prop where
  scratch : scratch a = scratch b
  request : request a = request b
  stack : stackPointer a = stackPointer b
  continuation : link a = link b
  kind : requestType p a = requestType p b
  context : context p a = context p b
  sequence : sequence p a = sequence p b
  distances : requestType p a ≠ 1#8 → distances p a = distances p b

def resultBytes (p : Placement) (s : Machine) : Except EthLib.Serialization.Rlp.RlpError (List (BitVec 8)) :=
  reference (requestIdValue p s) (requestType p s) (sequence p s) (distances p s)

def outputAgrees (p : Placement) (s t : Machine) : Prop :=
  ∃ bytes, resultBytes p s = .ok bytes ∧
    Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) t bytes.length (destination s) = bytes

/-- Timing is expressed in a public event-cost model. Physical deployments must
justify the cost model for their selected CPU, memory, translation and scheduling
context. The functional Sail execution does not establish physical latency. -/
def traceCost (cost : Access → Nat) (events : List Access) : Nat := (events.map cost).sum

end Discv5.RequestMessage.RISCV64
