import Models.Discv5ShellEndpointLinuxRISCV64Flow
import Reference.Discv5ShellEndpoint

namespace Discv5.ShellEndpoint.LinuxRISCV64

open LeanRV64D
open Discv5.ENREndpoint (Endpoint)
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

/-- Linux RV64GC calling boundary with compressed instructions enabled,
Zicfilp inactive, an aligned stack, and live ordinary RAM leases. The
physical backing and peer condition exclude aliases into live code,
input, output or OS translation metadata. -/
structure Entry (place : Placement) (s : Machine) : Prop where
  boundary : LinuxBoundary place (pc s) (source s) (destination s) s
  image : ∀ i < imageBytes.length,
    place.mapping.byteAt (pc s + BitVec.ofNat 64 i) = imageBytes[i]!
  width : (code (pc s)).Valid
  alignment : (pc s).toNat % 4 = 0
  inputExtent : (input (source s)).Valid
  outputExtent : (output (destination s)).Valid
  inputAlignment : (source s).toNat % 8 = 0
  outputAlignment : (destination s).toNat % 8 = 0
  sp : ∃ sp, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  initialPC : s.regs.get? .PC = some (pc s)
  fullRegs : ∃ rf, agrees s rf
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnOutside : ¬(code (pc s)).Contains (link s)
  returnExecutable : place.mapping.executable (link s)

def Completed (s t : Machine) (events : List Observation) : Prop :=
  Replay (pc s) (link s) s events t ∧ t.regs.get? .PC = some (link s)

def Granted (place : Placement) (s : Machine) (event : Observation) : Prop :=
  (∀ f ∈ event.fetches, ∀ i < f.2,
    (code (pc s)).Contains (f.1 + BitVec.ofNat 64 i) ∧
      place.mapping.executable (f.1 + BitVec.ofNat 64 i)) ∧
  (∀ a w, event.read = some (a, w) → (w = 2 ∨ w = 4 ∨ w = 8) ∧ a.toNat % w = 0 ∧
    ∀ i < w, (input (source s)).Contains (a + BitVec.ofNat 64 i) ∧
      place.mapping.readable (a + BitVec.ofNat 64 i)) ∧
  (∀ a w, event.write = some (a, w) → (w = 4 ∨ w = 8) ∧ a.toNat % w = 0 ∧
    ∀ i < w, (output (destination s)).Contains (a + BitVec.ofNat 64 i) ∧
      place.writable (a + BitVec.ofNat 64 i))

def Peer (place : Placement) (s : Machine) (a : Address) : Prop :=
  place.ordinary a ∧
  (∀ v, leased (source s) (pc s) v → place.backing v ≠ a) ∧
  ¬Owned place (destination s) a

def patch (s : Machine) (a : Address) (b : BitVec 8) : Machine :=
  {s with mem := s.mem.insert a.toNat b}

structure PublicEq (a b : Machine) (left right : Placement) : Prop where
  pc : pc a = pc b
  link : link a = link b
  inputAddress : source a = source b
  outputAddress : destination a = destination b
  ipv4 : ((fields left.mapping (source a)).family = 2#16) ↔
    ((fields right.mapping (source b)).family = 2#16)
  ipv6 : ((fields left.mapping (source a)).family = 10#16) ↔
    ((fields right.mapping (source b)).family = 10#16)
  prefixMatch : (fields left.mapping (source a)).family = 10#16 →
    zeroPrefix (fields left.mapping (source a)) = zeroPrefix (fields right.mapping (source b))
  mappingTag : (fields left.mapping (source a)).family = 10#16 →
    zeroPrefix (fields left.mapping (source a)) = true →
    (((fields left.mapping (source a)).ipv6High.extractLsb' 16 16 = 65535#16) ↔
      ((fields right.mapping (source b)).ipv6High.extractLsb' 16 16 = 65535#16))

def outputView (place : Placement) (s : Machine) : LinuxMapping :=
  {place.mapping with byteAt := fun v => s.mem[(place.backing v).toNat]?.getD 0}

def readEndpoint (place : Placement) (s : Machine) (p : Address) : Endpoint :=
  ⟨mappedBytes (outputView place s) p 8, mappedBytes (outputView place s) (p + 8#64) 8,
    mappedBytes (outputView place s) (p + 16#64) 8, mappedBytes (outputView place s) (p + 24#64) 8⟩

/-- Costs in a fixed public latency context depend on the executed integer
instruction and its ordinary-RAM access addresses and widths. Input bytes
may vary while those costs agree. The caller retains volatile registers
privately and publishes the status and emitted fields. -/
def time (cost : Observation → Nat) (events : List Observation) : Nat := (events.map cost).sum

def requirements : Requirements where
  image := Discv5.ShellEndpoint.LinuxRISCV64.image
  reference := ∀ place s t events, Entry place s → Completed s t events →
    let f := fields place.mapping (source s)
    let result := reference f
    t.regs.get? .x10 = some result.1 ∧ readEndpoint place t (destination s) = result.2
  abi := ∀ place s t events, Entry place s → Completed s t events →
    Kept s t ∧ t.regs.get? .PC = some (link s)
  memorySafety := ∀ place s t events, Entry place s → Completed s t events →
    (∀ event ∈ events, Granted place s event) ∧
    ∀ a, ¬Owned place (destination s) a → t.mem[a.toNat]? = s.mem[a.toNat]?
  termination := ∀ place s, Entry place s → ∃ t events, Completed s t events ∧ events.length ≤ 32 ∧
    (∀ other trace, Completed s other trace → other = t ∧ trace = events) ∧
    ∀ mid steps, Replay (pc s) (link s) s steps mid → steps.length ≤ 32
  concurrency := ∀ place s t events, Entry place s → Completed s t events →
    ∀ a b, Peer place s a → ∀ mid before after,
      Replay (pc s) (link s) s before mid →
      Replay (pc s) (link s) mid after t → events = before ++ after →
      Replay (pc s) (link s) (patch mid a b) after (patch t a b)
  publicTrace := ∀ left right a b af bf ta tb, Entry left a → Entry right b → PublicEq a b left right →
    Completed a af ta → Completed b bf tb → ta = tb ∧ af.regs.get? .PC = bf.regs.get? .PC
  disclosure := ∀ left right a b af bf ta tb, Entry left a → Entry right b → PublicEq a b left right →
    reference (fields left.mapping (source a)) = reference (fields right.mapping (source b)) →
    Completed a af ta → Completed b bf tb → af.regs.get? .x10 = bf.regs.get? .x10 ∧
      readEndpoint left af (destination a) = readEndpoint right bf (destination b)
  timing := ∀ cost left right a b af bf ta tb, Entry left a → Entry right b → PublicEq a b left right →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects := ∀ place s t events, Entry place s → Completed s t events →
    Kept s t ∧ t.sailOutput = s.sailOutput ∧ t.tags = s.tags ∧ ∀ event ∈ events, Granted place s event

end Discv5.ShellEndpoint.LinuxRISCV64
