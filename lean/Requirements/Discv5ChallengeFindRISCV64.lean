import Models.Discv5ChallengeFindRISCV64Boundary

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

def Completed (base : Address) (s t : Machine) (trace : List Access) : Prop :=
  Replay base (link s) s trace t ∧ t.regs.get? .PC = some (link s)

def referenceResult (p : Placement) (s : Machine) : Result :=
  reference (slotData p s) (request p s) (endpointBytes p s) (clock p s) (any s)

def resultAddress (p : Placement) (s : Machine) : Address :=
  ((referenceResult p s).selected.map (slotAddress (table p s))).getD 0

def OwnedPhysical (p : Placement) (s : Machine) (phys : Address) : Prop :=
  ∃ v, Written p s v ∧ phys = p.physical v

def ABI (s t : Machine) : Prop :=
  t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
  (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Kept s t

def Granted (p : Placement) (s : Machine) (base : Address) (e : Access) : Prop :=
  (∀ fetch ∈ e.granules, (fetch.2 = 2 ∨ fetch.2 = 4) ∧ ∀ i < fetch.2,
    InputCode base (fetch.1 + BitVec.ofNat 64 i) ∧ p.executable (fetch.1 + BitVec.ofNat 64 i)) ∧
  (∀ a w, e.read = some (a, w) → ∀ i < w,
    (InputData p s (a + BitVec.ofNat 64 i) ∨ (stack s).Contains (a + BitVec.ofNat 64 i)) ∧
      p.readable (a + BitVec.ofNat 64 i)) ∧
  (∀ a w, e.write = some (a, w) → ∀ i < w,
    Written p s (a + BitVec.ofNat 64 i) ∧ p.writable (a + BitVec.ofNat 64 i) ∧
      p.ordinary (p.physical (a + BitVec.ofNat 64 i)))

def Protected (p : Placement) (s : Machine) (base : Address) (a : Address) : Prop :=
  InputCode base a ∨ InputData p s a ∨ Written p s a

def ProtectedPhysical (p : Placement) (s : Machine) (base phys : Address) : Prop :=
  ∃ a, Protected p s base a ∧ p.physical a = phys

def StableLoan (p : Placement) (s t : Machine) (base : Address) : Prop :=
  RAMFrame p.ordinary s t ∧ ∀ a, Protected p s base a → (view p t).byteAt a = (view p s).byteAt a

/-- Layout, identifier and endpoint match flags, timestamps, and stack and text placements are the
public observation. The caller keeps saved values, input bytes and volatile
registers private. Physical timing is scoped to a common public platform state
with address-dependent, data-independent costs for modeled integer instructions
and ordinary memory. -/
structure PublicEq (p q : Placement) (s t : Machine) : Prop where
  stack : stackPointer s = stackPointer t
  link : link s = link t
  context : context s = context t
  needle : needle s = needle t
  endpoint : endpoint s = endpoint t
  table : table p s = table q t
  clockAddress : clockAddress s = clockAddress t
  clock : clock p s = clock q t
  fallback : any s = any t
  sent : ∀ i < slotCount, (slotData p s i).sent = (slotData q t i).sent
  matchesID : ∀ i < slotCount,
    ChallengeFind.matchesID (request p s) (slotData p s i) = ChallengeFind.matchesID (request q t) (slotData q t i)
  matchesEndpoint : ∀ i < slotCount,
    ChallengeFind.matchesEndpoint (endpointBytes p s) (slotData p s i) =
      ChallengeFind.matchesEndpoint (endpointBytes q t) (slotData q t i)

def cost (latency : Access → Nat) (trace : List Access) : Nat := (trace.map latency).sum

def localOperation : instruction → Bool
  | .ITYPE (_, _, _, .ADDI) | .ITYPE (_, _, _, .SLTIU) | .UTYPE (_, _, .LUI) |
    .RTYPE (_, _, _, .ADD) | .RTYPE (_, _, _, .OR) | .RTYPE (_, _, _, .XOR) |
    .BTYPE (_, _, _, .BEQ) | .BTYPE (_, _, _, .BNE) | .BTYPE (_, _, _, .BLTU) | .BTYPE (_, _, _, .BGEU) |
    .LOAD (_, _, _, false, 8) | .LOAD (_, _, _, true, 1) | .STORE (_, _, _, 8) |
    .JAL (_, .Regidx 0) | .JAL (-6334, .Regidx 1) | .JAL (-6350, .Regidx 1) | .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def requirements : Requirements where
  image := image
  reference := ∀ p s t base trace, Entry p s base → Completed base s t trace →
    t.regs.get? .x10 = some (resultAddress p s) ∧
    ∀ i < slotCount, mappedBytes (view p t) (sentAddress p s i) 8 =
        if i ∈ (referenceResult p s).cleared then 0 else (slotData p s i).sent
  abi := ∀ p s t base trace, Entry p s base → Completed base s t trace → ABI s t
  memorySafety := ∀ p s t base trace, Entry p s base → Completed base s t trace →
    (∀ e ∈ trace, Granted p s base e) ∧
      ∀ phys, ¬OwnedPhysical p s phys → t.mem[phys.toNat]? = s.mem[phys.toNat]?
  termination := ∀ p s base, Entry p s base → ∃ t trace, Completed base s t trace ∧ trace.length ≤ 20000 ∧
    (∀ u other, Completed base s u other → u = t ∧ other = trace) ∧
    (∀ u events, Replay base (link s) s events u → events.length ≤ trace.length)
  concurrency :=
    (∀ p s t base trace phys, Entry p s base → Completed base s t trace → p.ordinary phys →
      ¬ProtectedPhysical p s base phys → ∀ e ∈ trace,
        (∀ f ∈ e.granules, ∀ i < f.2, p.physical (f.1 + BitVec.ofNat 64 i) ≠ phys) ∧
        (∀ a w, e.read = some (a, w) → ∀ i < w, p.physical (a + BitVec.ofNat 64 i) ≠ phys) ∧
        (∀ a w, e.write = some (a, w) → ∀ i < w, p.physical (a + BitVec.ofNat 64 i) ≠ phys)) ∧
    (∀ p s t trace base other, Entry p s base → Completed base s t trace →
      StableLoan p s {s with mem := other} base → Entry p {s with mem := other} base →
      ∃ peerFinal, Completed base {s with mem := other} peerFinal trace ∧
        peerFinal.regs.get? .x10 = t.regs.get? .x10 ∧
        ∀ phys, ¬OwnedPhysical p s phys → peerFinal.mem[phys.toNat]? = other[phys.toNat]?)
  publicTrace := ∀ p q s u t v base x y, Entry p s base → Entry q u base → PublicEq p q s u →
    Completed base s t x → Completed base u v y → x = y ∧ t.regs.get? .PC = v.regs.get? .PC
  disclosure := ∀ p q s u t v base x y, Entry p s base → Entry q u base → PublicEq p q s u →
    Completed base s t x → Completed base u v y → t.regs.get? .x10 = v.regs.get? .x10
  timing := ∀ latency p q s u t v base x y, Entry p s base → Entry q u base → PublicEq p q s u →
    Completed base s t x → Completed base u v y → cost latency x = cost latency y
  effects :=
    (∀ site ∈ sites, localOperation site.scalar = true) ∧
    (∀ site ∈ Discv5.Model.ByteEqual.RISCV64.sites, localOperation site.scalar = true) ∧
    ∀ p s t base trace, Entry p s base → Completed base s t trace →
      t.tags = s.tags ∧ t.sailOutput = s.sailOutput

end Discv5.ChallengeFind.RISCV64
