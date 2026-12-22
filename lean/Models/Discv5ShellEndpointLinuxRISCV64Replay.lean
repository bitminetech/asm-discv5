import Models.RISCV64MetadataFrame
import Models.Discv5ShellEndpointLinuxRISCV64
import Models.Discv5ENREndpointRISCV64RAM
import Models.Discv5LoadBERISCV64Replay
import Reference.Discv5ShellEndpoint

noncomputable section

namespace Discv5.ShellEndpoint.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding Site Machine granulesAt)
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite)

abbrev Slot := Fin 42

def siteAt (i : Slot) : Site := sites[i.val]'(by exact i.isLt)
def sitePC (base : Address) (i : Slot) : Address := base + BitVec.ofNat 64 (siteAt i).offset

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 | .x28 | .x29 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  output : t.sailOutput = s.sailOutput
  counter : t.cycleCount = s.cycleCount
  choice : t.choiceState = s.choiceState

def executeScalar : instruction → SailM ExecutionResult
  | .JAL (imm, dst) => execute_JAL imm dst
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let before ← get_arch_pc ()
  set_next_pc (before + BitVec.ofNat 64 width)
  match ← executeLeaf i with
  | .Retire_Success () => tick_pc (); pure true
  | _ => pure false

def pc (s : Machine) : Address := (s.regs.get? .PC).getD 0
def link (s : Machine) : Address := (s.regs.get? .x1).getD 0
def source (s : Machine) : Address := (s.regs.get? .x10).getD 0
def destination (s : Machine) : Address := (s.regs.get? .x11).getD 0

def fields (m : LinuxMapping) (p : Address) : Sockaddr :=
  ⟨mappedBytes m p 2, UInt8.ofBitVec (mappedBytes m (p + 2#64) 1),
    UInt8.ofBitVec (mappedBytes m (p + 3#64) 1), mappedBytes m (p + 4#64) 4,
    mappedBytes m (p + 8#64) 8, mappedBytes m (p + 16#64) 8⟩

/-- Physical backing separates emitted endpoint bytes from the stable source
socket-address bytes, executable bytes and page metadata, including virtual aliases. -/
structure Placement where
  mapping : LinuxMapping
  backing : Address → Address
  ordinary : Address → Prop
  writable : Address → Prop

def code (base : Address) : Region := ⟨base, 140⟩
/-- All callers pass an owned socket-address storage buffer, including when
the contained address is IPv4. The adapter inspects at most its first 24 bytes. -/
def input (p : Address) : Region := ⟨p, 24⟩
def output (p : Address) : Region := ⟨p, 32⟩

def leased (p base : Address) (v : Address) : Prop :=
  (code base).Contains v ∨ (input p).Contains v

def Owned (place : Placement) (dst p : Address) : Prop :=
  ∃ v, (output dst).Contains v ∧ place.backing v = p

def Stable (place : Placement) (base p : Address) (s t : Machine) : Prop :=
  Kept s t ∧ MetadataFrame place.ordinary s t ∧
    ∀ v, leased p base v → t.mem[(place.backing v).toNat]? = s.mem[(place.backing v).toNat]?

structure LinuxBoundary (place : Placement) (base src dst : Address) (initial : Machine) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Stable place base src initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRAM : ∀ s, Stable place base src initial s → ∀ a w,
    (w = 2 ∨ w = 4) → Span (code base) a w →
    ReadAt place.mapping s a (place.backing a) w (.InstructionFetch ())
  dataRAM : ∀ s, Stable place base src initial s → ∀ a w,
    (w = 2 ∨ w = 4 ∨ w = 8) → a.toNat % w = 0 → Span (input src) a w →
    ReadAt place.mapping s a (place.backing a) w (.Load .Data)
  storeRAM : ∀ s, Stable place base src initial s → ∀ a w,
    (w = 4 ∨ w = 8) → a.toNat % w = 0 → Span (output dst) a w →
    OrdinaryWrite s a (place.backing a) w
  fetchContiguous : ∀ a w, (w = 2 ∨ w = 4) → Span (code base) a w →
    ∀ i < w, place.backing (a + BitVec.ofNat 64 i) = place.backing a + BitVec.ofNat 64 i
  dataContiguous : ∀ a w, (w = 2 ∨ w = 4 ∨ w = 8) → a.toNat % w = 0 → Span (input src) a w →
    ∀ i < w, place.backing (a + BitVec.ofNat 64 i) = place.backing a + BitVec.ofNat 64 i
  storeContiguous : ∀ a w, (w = 4 ∨ w = 8) → a.toNat % w = 0 → Span (output dst) a w →
    ∀ i < w, place.backing (a + BitVec.ofNat 64 i) = place.backing a + BitVec.ofNat 64 i
  ordinaryBacking : ∀ a, leased src base a ∨ (output dst).Contains a → place.ordinary (place.backing a)
  noAlias : ∀ a b, (output dst).Contains a → (leased src base b ∨ (output dst).Contains b) →
    a ≠ b → place.backing a ≠ place.backing b
  protectedSeparate : ∀ a, leased src base a → ¬(output dst).Contains a
  unmasked : ∀ s, Stable place base src initial s → ∀ a, (input src).Contains a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  dataProfile : ∀ s, Stable place base src initial s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  executeGrant : ∀ a, (code base).Contains a → place.mapping.executable a
  readGrant : ∀ a, (input src).Contains a → place.mapping.readable a
  writeGrant : ∀ a, (output dst).Contains a → place.writable a

structure Observation where
  pc : Address
  fetches : List (Address × Nat)
  read : Option (Address × Nat)
  write : Option (Address × Nat)

def observe (base : Address) (i : Site) (s : Machine) : Observation :=
  let loc := base + BitVec.ofNat 64 i.offset
  let read := match i.scalar with
    | .LOAD (off, _, _, _, width) => some (source s + off.signExtend 64, width)
    | _ => none
  let write := match i.scalar with
    | .STORE (off, _, _, width) => some (destination s + off.signExtend 64, width)
    | _ => none
  ⟨loc, granulesAt loc i.encoding, read, write⟩

inductive Replay (base stop : Address) : Machine → List Observation → Machine → Prop
  | done (s : Machine) : Replay base stop s [] s
  | next {s t u : Machine} {tail : List Observation} (i : Site)
      (member : i ∈ sites) (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 i.offset))
      (inside : pc s ≠ stop)
      (fetched : (fetch ()).run s = .ok i.encoding.fetchResult s)
      (decoded : i.encoding.decode.run s = .ok i.instr s)
      (retired : (retireDecoded i.encoding.width i.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) : Replay base stop s (observe base i s :: tail) u

end Discv5.ShellEndpoint.LinuxRISCV64
