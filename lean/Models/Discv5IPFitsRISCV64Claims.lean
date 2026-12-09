import Models.Discv5IPFitsRISCV64FullReplay
import Models.Discv5IPFitsRISCV64Native

namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

def OwnsPhysical (place : Placement) (state : Machine) (physical : Address) : Prop :=
  ∃ addr, (stack state).Contains addr ∧ physical = place.physical addr

structure Frame (place : Placement) (initial current : Machine) : Prop where
  stable : Stable place initial current
  outside : ∀ physical, ¬ OwnsPhysical place initial physical →
    current.mem[physical.toNat]? = initial.mem[physical.toNat]?

structure PublicInputs (p q : Placement) (s t : Machine) : Prop where
  policy : policy p s = policy q t
  candidate : candidate p s = candidate q t
  bucket : (s.regs.get? .x12).getD 0 = (t.regs.get? .x12).getD 0
  excluded : (s.regs.get? .x13).getD 0 = (t.regs.get? .x13).getD 0
  slot : ∀ i < slots, slot p s i = slot q t i


structure PublicEq (p q : Placement) (a b : Machine) (baseA baseB : Address) : Prop extends PublicInputs p q a b where
  code : baseA = baseB
  stackPointer : stackPointer a = stackPointer b
  continuation : returnPC a = returnPC b
  context : context a = context b
  state : stateBase p a = stateBase q b
  candidatePointer : candidateBase a = candidateBase b


def EventGranted (p : Placement) (s : Machine) : Event → Prop
  | .caller obs =>
      (∀ a w, obs.read = some (a, w) → ∀ i < w,
        (InputData p s (a + BitVec.ofNat 64 i) ∨ (stack s).Contains (a + BitVec.ofNat 64 i)) ∧ p.readable (a + BitVec.ofNat 64 i)) ∧
      (∀ a w, obs.write = some (a, w) → ∀ i < w,
        (stack s).Contains (a + BitVec.ofNat 64 i) ∧ p.writable (a + BitVec.ofNat 64 i))
  | .lan obs => ∀ a w, obs.read = some (a, w) → ∀ i < w,
      InputData p s (a + BitVec.ofNat 64 i) ∧ p.readable (a + BitVec.ofNat 64 i)
  | .prefix obs => ∀ a, obs.data = some a → InputData p s a ∧ p.readable a


def FetchGranted (p : Placement) (base : Address) : Event → Prop
  | .caller access => ∀ fetch ∈ access.granules, ∀ i < fetch.2,
      (callerCode base).Contains (fetch.1 + BitVec.ofNat 64 i) ∧ p.executable (fetch.1 + BitVec.ofNat 64 i)
  | .lan obs => ∀ fetch ∈ obs.fetches, ∀ i < fetch.2,
      (lanCode base).Contains (fetch.1 + BitVec.ofNat 64 i) ∧ p.executable (fetch.1 + BitVec.ofNat 64 i)
  | .prefix obs => ∀ fetch ∈ obs.fetches, ∀ i < fetch.2,
      (prefixCode base).Contains (fetch.1 + BitVec.ofNat 64 i) ∧ p.executable (fetch.1 + BitVec.ofNat 64 i)



def ExecutedEvent (base : Address) : Event → Prop
  | .caller access => ∃ (site : Discv5.LogDistance.RISCV64.Site) (s t : Machine), site ∈ sites ∧
      access = observed s (base + BitVec.ofNat 64 site.offset) site ∧
      s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) ∧
      (fetch ()).run s = .ok site.encoding.fetchResult s ∧
      site.encoding.decode.run s = .ok site.instr s ∧
      (retireDecoded site.encoding.width site.instr).run s = .ok true t
  | .lan obs => ∃ (site : Discv5.LoadBE.RISCV64.Site) (s t : Machine), site ∈ Discv5.IPLAN.RISCV64.sites ∧
      obs = Discv5.IPLAN.RISCV64.observe (lanTarget base) site s ∧
      s.regs.get? .PC = some (lanTarget base + BitVec.ofNat 64 site.offset) ∧
      (fetch ()).run s = .ok site.encoding.fetchResult s ∧
      site.encoding.decode.run s = .ok site.instr s ∧
      (Discv5.IPLAN.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t
  | .prefix obs => ∃ (site : Discv5.LoadBE.RISCV64.Site) (s t : Machine), site ∈ Discv5.Model.PrefixEqual.RISCV64.sites ∧
      obs = Discv5.Model.PrefixEqual.RISCV64.observe (prefixTarget base) site s ∧
      s.regs.get? .PC = some (prefixTarget base + BitVec.ofNat 64 site.offset) ∧
      (fetch ()).run s = .ok site.encoding.fetchResult s ∧
      site.encoding.decode.run s = .ok site.instr s ∧
      (Discv5.Model.PrefixEqual.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t


def EventAt (base : Address) (s : Machine) : Event → Prop
  | .caller access => ∃ site ∈ sites, access = observed s (base + BitVec.ofNat 64 site.offset) site ∧
      s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)
  | .lan obs => ∃ site ∈ Discv5.IPLAN.RISCV64.sites, obs = Discv5.IPLAN.RISCV64.observe (lanTarget base) site s ∧
      s.regs.get? .PC = some (lanTarget base + BitVec.ofNat 64 site.offset)
  | .prefix obs => ∃ site ∈ Discv5.Model.PrefixEqual.RISCV64.sites, obs = Discv5.Model.PrefixEqual.RISCV64.observe (prefixTarget base) site s ∧
      s.regs.get? .PC = some (prefixTarget base + BitVec.ofNat 64 site.offset)

inductive TracedRun (base stop : Address) : Machine → List Event → Machine → Prop where
  | done (s : Machine) : TracedRun base stop s [] s
  | next {s t u : Machine} {event : Event} {tail : List Event}
      (running : s.regs.get? .PC ≠ some stop) (step : NativeStep s t)
      (observed : EventAt base s event) (rest : TracedRun base stop t tail u) :
      TracedRun base stop s (event :: tail) u


def eventFetches : Event → List (Address × Nat)
  | .caller a => a.granules
  | .lan a => a.fetches
  | .prefix a => a.fetches

def eventRead : Event → Option (Address × Nat)
  | .caller a => a.read
  | .lan a => a.read
  | .prefix a => a.data.map (fun address => (address, 1))

def eventWrite : Event → Option (Address × Nat)
  | .caller a => a.write
  | .lan _ | .prefix _ => none

def EventWrites (event : Event) (address : Address) : Prop :=
  ∃ base width i, eventWrite event = some (base, width) ∧ i < width ∧ address = base + BitVec.ofNat 64 i

def EventTouches (event : Event) (address : Address) : Prop :=
  (∃ fetch ∈ eventFetches event, ∃ i < fetch.2, address = fetch.1 + BitVec.ofNat 64 i) ∨
  (∃ base width i, eventRead event = some (base, width) ∧ i < width ∧ address = base + BitVec.ofNat 64 i) ∨
  EventWrites event address

def SeparatePhysical (p q : Placement) (a b : Machine) (baseA baseB : Address) : Prop :=
  (∀ x y, (stack a).Contains x → (InputData q b y ∨ (stack b).Contains y ∨ InputCode baseB y) → p.physical x ≠ q.physical y) ∧
  (∀ x y, (stack b).Contains x → (InputData p a y ∨ (stack a).Contains y ∨ InputCode baseA y) → q.physical x ≠ p.physical y)


end Discv5.IPFits.RISCV64
