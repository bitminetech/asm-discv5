import Models.Discv5SetEndpointRISCV64Native
import Models.Discv5SetEndpointRISCV64Public

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

def EntryChildGranted (p : Placement) (initial : Machine) (base : Address)
    (e : Discv5.EntrySet.RISCV64.Access) : Prop :=
  (∀ g ∈ e.fetches, ∀ i < g.2, let a := g.1 + BitVec.ofNat 64 i
    Text base a ∧ p.executable a ∧ p.ordinary (p.physical a)) ∧
  (∀ a n, e.read = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    Readable initial base b ∧ p.readable b ∧ p.ordinary (p.physical b)) ∧
  (∀ a n, e.write = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    Writable initial b ∧ p.writable b ∧ p.ordinary (p.physical b))

def StoreChildGranted (p : Placement) (initial : Machine) (base : Address)
    (e : Discv5.StoreBE.RISCV64.Access) : Prop :=
  (∀ g ∈ e.granules, ∀ i < g.2, let a := g.1 + BitVec.ofNat 64 i
    Text base a ∧ p.executable a ∧ p.ordinary (p.physical a)) ∧
  (∀ a, e.write = some a → Writable initial a ∧ p.writable a ∧ p.ordinary (p.physical a))

def CallerGranted (p : Placement) (initial : Machine) (base : Address) (e : Access) : Prop :=
  (∀ g ∈ e.fetches, ∀ i < g.2, let a := g.1 + BitVec.ofNat 64 i
    Text base a ∧ p.executable a ∧ p.ordinary (p.physical a)) ∧
  (∀ a n, e.read = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    Readable initial base b ∧ p.readable b ∧ p.ordinary (p.physical b)) ∧
  (∀ a n, e.write = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    Writable initial b ∧ p.writable b ∧ p.ordinary (p.physical b))

def EventGranted (p : Placement) (s : Machine) (base : Address) : Event → Prop
  | .caller e => CallerGranted p s base e
  | .entrySet e => EntryChildGranted p s base e
  | .storeBE e => StoreChildGranted p s base e

def Protected (s : Machine) (base a : Address) : Prop := Text base a ∨ Readable s base a ∨ Writable s a

def eventFetches : Event → List (Address × Nat)
  | .caller e => e.fetches
  | .entrySet e => e.fetches
  | .storeBE e => e.granules

def eventRead : Event → Option (Address × Nat)
  | .caller e => e.read
  | .entrySet e => e.read
  | .storeBE _ => none

def eventWrite : Event → Option (Address × Nat)
  | .caller e => e.write
  | .entrySet e => e.write
  | .storeBE e => e.write.map fun a => (a,1)

def EventFootprint (e : Event) (a : Address) : Prop :=
  (∃ g ∈ eventFetches e, ∃ i < g.2, a = g.1 + BitVec.ofNat 64 i) ∨
  (∃ addr n, eventRead e = some (addr,n) ∧ ∃ i < n, a = addr + BitVec.ofNat 64 i) ∨
  (∃ addr n, eventWrite e = some (addr,n) ∧ ∃ i < n, a = addr + BitVec.ofNat 64 i)

def NativeStackBound (s u : Machine) : Prop := ∃ sp,
  u.regs.get? .x2 = some sp ∧ (stack s).base.toNat ≤ sp.toNat ∧ sp.toNat ≤ (stackPointer s).toNat

def OwnsPhysical (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ a, Writable s a ∧ physical = p.physical a

def PeerOutside (p : Placement) (s : Machine) (base peer : Address) : Prop :=
  p.ordinary peer ∧ ∀ a, Protected s base a → p.physical a ≠ peer

def Separate (p q : Placement) (s t : Machine) (base other : Address) : Prop :=
  (∀ a b, Writable s a → Protected t other b → p.physical a ≠ q.physical b) ∧
  (∀ a b, Writable t b → Protected s base a → q.physical b ≠ p.physical a)

def PhysicalWrite (p : Placement) (e : Event) (physical : Address) : Prop :=
  ∃ a n i, eventWrite e = some (a,n) ∧ i < n ∧ p.physical (a + BitVec.ofNat 64 i) = physical

def PhysicalTouch (p : Placement) (e : Event) (physical : Address) : Prop :=
  ∃ a, EventFootprint e a ∧ p.physical a = physical

/-- A retirement and its exact access label for the fixed linked image.
Caller and EntrySet labels are computed from the actual pre-retirement
registers, while leaf labels come from the registered one-step models. -/
inductive NativeObservation (base : Address) : Machine → Event → Machine → Prop where
  | caller {s t : Machine} (i : SiteIndex)
      (pc : s.regs.get? .PC = some (sitePC base i))
      (step : (LeanRV64D.Functions.fetch ()).run s = .ok (siteAt i).encoding.fetchResult s)
      (decode : (siteAt i).encoding.decode.run s = .ok (siteAt i).instr s)
      (retire : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t) :
      NativeObservation base s (.caller (observe s (sitePC base i) (siteAt i))) t
  | entrySet {s t : Machine} (i : Discv5.EntrySet.RISCV64.SiteIndex)
      (pc : s.regs.get? .PC = some (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i))
      (step : (LeanRV64D.Functions.fetch ()).run s = .ok (Discv5.EntrySet.RISCV64.siteAt i).encoding.fetchResult s)
      (decode : (Discv5.EntrySet.RISCV64.siteAt i).encoding.decode.run s =
        .ok (Discv5.EntrySet.RISCV64.siteAt i).instr s)
      (retire : (Discv5.EntrySet.RISCV64.retireDecoded (Discv5.EntrySet.RISCV64.siteAt i).encoding.width
        (Discv5.EntrySet.RISCV64.siteAt i).instr).run s = .ok true t) :
      NativeObservation base s (.entrySet (Discv5.EntrySet.RISCV64.observe s
        (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i) (Discv5.EntrySet.RISCV64.siteAt i))) t
  | copy {s t : Machine} {event : Discv5.Copy.RISCV64.Access}
      (step : Discv5.Copy.RISCV64.Retires (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) s [event] t) :
      NativeObservation base s (.entrySet (Discv5.EntrySet.RISCV64.copyAccess event)) t
  | storeBE {s t : Machine} {event : Discv5.StoreBE.RISCV64.Access}
      (step : Discv5.StoreBE.RISCV64.Retires (storeBEPC base) s [event] t) :
      NativeObservation base s (.storeBE event) t

inductive ObservedNativeRun (base stop : Address) : Machine → List Event → Machine → Prop where
  | done (s : Machine) : ObservedNativeRun base stop s [] s
  | next {s t u : Machine} {e : Event} {tail : List Event}
      (inside : s.regs.get? .PC ≠ some stop)
      (step : NativeObservation base s e t)
      (rest : ObservedNativeRun base stop t tail u) :
      ObservedNativeRun base stop s (e :: tail) u

end Discv5.SetEndpoint.RISCV64
