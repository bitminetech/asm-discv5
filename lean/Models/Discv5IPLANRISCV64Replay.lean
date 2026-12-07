import Models.Discv5IPLANRISCV64
import Reference.Discv5IPLAN
import Models.Discv5LoadBERISCV64Replay
import Models.RISCV64RAMFrame

noncomputable section

namespace Discv5.IPLAN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding Site Machine granulesAt)

abbrev Slot := Fin 53
def siteAt (i : Slot) : Site := sites[i.val]'(by exact i.isLt)
def sitePC (base : Address) (i : Slot) : Address := base + BitVec.ofNat 64 (siteAt i).offset

def writable : Register → Bool
  | .PC | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, writable r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  output : t.sailOutput = s.sailOutput
  counter : t.cycleCount = s.cycleCount
  choice : t.choiceState = s.choiceState

def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .SHIFTIOP (amount, src, dst, op) => execute_SHIFTIOP amount src dst op
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .JAL (imm, dst) => execute_JAL imm dst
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
def endpoint (s : Machine) : Address := (s.regs.get? .x10).getD 0

def family (m : LinuxMapping) (p : Address) : Address := mappedBytes m (p + 8#64) 8

def address (m : LinuxMapping) (p : Address) : AddressBytes :=
  ⟨mappedBytes m (p + 16#64) 8, mappedBytes m (p + 24#64) 8⟩

/-- A physical backing projection for the code and endpoint. Ordinary peer
bytes cannot overlap page-table metadata and cannot overwrite any leased
physical byte, even through another virtual mapping. -/
structure Placement where
  mapping : LinuxMapping
  backing : Address → Address
  ordinary : Address → Prop

def code (base : Address) : Region := ⟨base, 172⟩
def input (p : Address) : Region := ⟨p + 8#64, 24⟩

def leased (p base : Address) (v : Address) : Prop :=
  (code base).Contains v ∨ (input p).Contains v

def Stable (place : Placement) (base p : Address) (s t : Machine) : Prop :=
  Kept s t ∧ RAMFrame place.ordinary s t ∧
    ∀ v, leased p base v →
      t.mem[(place.backing v).toNat]? = s.mem[(place.backing v).toNat]?

structure LinuxBoundary (place : Placement) (base p : Address) (initial : Machine) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Stable place base p initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRAM : ∀ s, Stable place base p initial s → ∀ a w,
    (w = 2 ∨ w = 4) → Span (code base) a w →
    ReadAt place.mapping s a (place.backing a) w (.InstructionFetch ())
  dataRAM : ∀ s, Stable place base p initial s → ∀ a w,
    (w = 1 ∨ w = 8) → (w = 8 → a.toNat % 8 = 0) → Span (input p) a w →
    ReadAt place.mapping s a (place.backing a) w (.Load .Data)
  fetchContiguous : ∀ a w, (w = 2 ∨ w = 4) → Span (code base) a w →
    ∀ i < w, place.backing (a + BitVec.ofNat 64 i) = place.backing a + BitVec.ofNat 64 i
  dataContiguous : ∀ a w, (w = 1 ∨ w = 8) → (w = 8 → a.toNat % 8 = 0) → Span (input p) a w →
    ∀ i < w, place.backing (a + BitVec.ofNat 64 i) = place.backing a + BitVec.ofNat 64 i
  ordinaryBacking : ∀ a, leased p base a → place.ordinary (place.backing a)
  unmasked : ∀ s, Stable place base p initial s → ∀ a, (input p).Contains a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  dataProfile : ∀ s, Stable place base p initial s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  executeGrant : ∀ a, (code base).Contains a → place.mapping.executable a
  readGrant : ∀ a, (input p).Contains a → place.mapping.readable a

structure Observation where
  pc : Address
  fetches : List (Address × Nat)
  read : Option (Address × Nat)

def observe (base : Address) (i : Site) (s : Machine) : Observation :=
  let loc := base + BitVec.ofNat 64 i.offset
  let read := match i.scalar with
    | .LOAD (off, .Regidx src, _, _, width) =>
      let value := if src = 10#5 then s.regs.get? .x10 else s.regs.get? .x12
      value.map fun v => (v + off.signExtend 64, width)
    | _ => none
  ⟨loc, granulesAt loc i.encoding, read⟩

/-- Bounded first-return replay through the linked code, using the live
Sail fetch, decoder, scalar instruction handler and PC tick. -/
inductive Replay (base stop : Address) : Machine → List Observation → Machine → Prop
  | done (s : Machine) : Replay base stop s [] s
  | next {s t u : Machine} {tail : List Observation} (i : Site)
      (member : i ∈ sites) (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 i.offset))
      (inside : pc s ≠ stop)
      (fetched : (fetch ()).run s = .ok i.encoding.fetchResult s)
      (decoded : i.encoding.decode.run s = .ok i.instr s)
      (retired : (retireDecoded i.encoding.width i.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) : Replay base stop s (observe base i s :: tail) u

end Discv5.IPLAN.RISCV64
