import Models.Discv5IPFitsRISCV64Claims

namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

def Completed (base : Address) (s t : Machine) (trace : List Event) : Prop :=
  Replay base (returnPC s) s trace t ∧ t.regs.get? .PC = some (returnPC s)

/-- Architectural timing assumes a fixed public machine and ordinary-memory
latency context: the latency of each selected simple integer instruction,
fetch and access is determined by the recorded event. The model excludes
measured cycles, speculation and other physical side channels. -/
def cost (latency : Event → Nat) (trace : List Event) : Nat := (trace.map latency).sum

/-- This read-only routing check has no callbacks, external operations, or shared
writable protocol state. Concurrent invocations may share their read-only input
and code loans. Each owns a separate stack, physically disjoint from the other
invocation's stack, inputs, and executable fetches. The concurrency clause
rules out write/read, write/write, and write/fetch conflicts at every actual
native prefix, including prefixes inside a linked callee. The trusted caller
keeps private spills and clobberable registers private and controls preparation,
invocation timing, and subsequent disclosure of the public result. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    t.regs.get? .x10 = some (result p s)
  abi := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    t.regs.get? .PC = some (returnPC s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      ∀ i < 13, savedGpr t i = savedGpr s i
  memorySafety := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    Frame p s t ∧ ∀ e ∈ trace, EventGranted p s e ∧ FetchGranted p base e ∧ ExecutedEvent base e
  termination := ∀ p s base, Entry p s base → ∃ n t,
    n ≤ 95146 ∧ NativeRun (returnPC s) s n t ∧ t.regs.get? .PC = some (returnPC s) ∧
    t.regs.get? .x10 = some (result p s) ∧ Frame p s t ∧
    (∀ m u, NativeRun (returnPC s) s m u → ∃ k, NativeRun (returnPC s) u k t ∧ m + k = n) ∧
    (∀ m u, NativeRun (returnPC s) s m u → m < n → ∃ v, NativeStep u v)
  concurrency := ∀ p q a b au bu baseA baseB n m,
    Entry p a baseA → Entry q b baseB → SeparatePhysical p q a b baseA baseB →
    NativeRun (returnPC a) a n au → NativeRun (returnPC b) b m bu →
    ∃ ta tb, TracedRun baseA (returnPC a) a ta au ∧ TracedRun baseB (returnPC b) b tb bu ∧
      ∀ x ∈ ta, ∀ y ∈ tb,
        (∀ i j, EventWrites x i → EventTouches y j → p.physical i ≠ q.physical j) ∧
        (∀ i j, EventWrites y i → EventTouches x j → q.physical i ≠ p.physical j)
  publicTrace := ∀ p q a b baseA baseB af bf ta tb,
    Entry p a baseA → Entry q b baseB → PublicEq p q a b baseA baseB →
    Completed baseA a af ta → Completed baseB b bf tb → ta = tb
  disclosure := ∀ p q a b baseA baseB af bf ta tb,
    Entry p a baseA → Entry q b baseB → PublicEq p q a b baseA baseB →
    Completed baseA a af ta → Completed baseB b bf tb → ta = tb ∧ af.regs.get? .x10 = bf.regs.get? .x10
  timing := ∀ latency p q a b baseA baseB af bf ta tb,
    Entry p a baseA → Entry q b baseB → PublicEq p q a b baseA baseB →
    Completed baseA a af ta → Completed baseB b bf tb → cost latency ta = cost latency tb
  effects := (∀ p s base t trace, Entry p s base → Completed base s t trace → Frame p s t) ∧
    ∀ p s base u n, Entry p s base → NativeRun (returnPC s) s n u →
      ∃ trace, trace.length = n ∧ TracedRun base (returnPC s) s trace u ∧
        ∀ event ∈ trace, EventGranted p s event ∧ FetchGranted p base event ∧ ExecutedEvent base event

end Discv5.IPFits.RISCV64
