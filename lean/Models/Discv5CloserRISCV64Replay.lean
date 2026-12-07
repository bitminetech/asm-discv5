import Models.Discv5CloserRISCV64
import Models.RISCV64LinuxRAM

noncomputable section

namespace Discv5.Model.Closer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding Site Machine)

def writable : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 | .x28 => true
  | _ => false

structure Preserves (initial final : Machine) : Prop where
  registers : ∀ register, writable register = false → final.regs.get? register = initial.regs.get? register
  memory : final.mem = initial.mem
  tags : final.tags = initial.tags
  output : final.sailOutput = initial.sailOutput
  counter : final.cycleCount = initial.cycleCount
  choice : final.choiceState = initial.choiceState

def pc (s : Machine) : Address := (s.regs.get? .PC).getD 0
def left (s : Machine) : Address := (s.regs.get? .x10).getD 0
def right (s : Machine) : Address := (s.regs.get? .x11).getD 0
def target (s : Machine) : Address := (s.regs.get? .x12).getD 0
def link (s : Machine) : Address := (s.regs.get? .x1).getD 0

/-- Select the pinned scalar handlers used by the comparator. No OS,
floating-point, atomic or privileged instruction is part of this leaf. -/
def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, source, target, op) => execute_ITYPE imm source target op
  | .BTYPE (imm, source₂, source₁, op) => execute_BTYPE imm source₂ source₁ op
  | .LOAD (imm, source, target, unsigned, width) => execute_LOAD imm source target unsigned width
  | .RTYPE (source₂, source₁, target, op) => execute_RTYPE source₂ source₁ target op
  | .JAL (imm, target) => execute_JAL imm target
  | .JALR (imm, source, target) => execute_JALR imm source target
  | _ => pure (.Illegal_Instruction ())

def executeLeaf (instr : instruction) : SailM ExecutionResult :=
  match expand instr with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar instr

def retireDecoded (width : Nat) (instr : instruction) : SailM Bool := do
  let before ← get_arch_pc ()
  set_next_pc (before + BitVec.ofNat 64 width)
  match ← executeLeaf instr with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

def fetchResult : Encoding → FetchResult
  | .compressed bits => .F_RVC bits
  | .base bits => .F_Base bits

/-- Physical fetch width is modeled separately from the number of decoded
instruction bytes. The aligned compressed return reads a full 4-byte grant. -/
def granulesAt (address : Address) (encoding : Encoding) : List (Address × Nat) :=
  if is_aligned_vaddr (.Virtaddr address) 4 then [(address, 4)]
  else match encoding with
    | .compressed _ => [(address, 2)]
    | .base _ => [(address, 2), (address + 2#64, 2)]

structure Observation where
  pc : Address
  fetches : List (Address × Nat)
  data : Option Address

def siteAt (index : Fin 17) : Site := sites[index.val]'(by exact index.isLt)

def sitePC (base : Address) (index : Fin 17) : Address :=
  base + BitVec.ofNat 64 (siteAt index).offset

def observationAt (base : Address) (site : Site) (data : Option Address) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding, data⟩

def observe (base : Address) (site : Site) (s : Machine) : Observation :=
  observationAt base site (match site.scalar with
    | .LOAD (_, .Regidx source, _, _, _) =>
      if source = 6#5 then s.regs.get? .x6
      else if source = 7#5 then s.regs.get? .x7
      else s.regs.get? .x28
    | _ => none)

def scanTrace (base a b target : Address) (i : Nat) : List Observation :=
  let off := BitVec.ofNat 64 i
  [observationAt base (siteAt 1) none, observationAt base (siteAt 2) (some (a + off)),
   observationAt base (siteAt 3) none, observationAt base (siteAt 4) (some (b + off)),
   observationAt base (siteAt 5) none, observationAt base (siteAt 6) (some (target + off)),
   observationAt base (siteAt 7) none, observationAt base (siteAt 8) none,
   observationAt base (siteAt 9) none]

def advanceTrace (base : Address) : List Observation :=
  [observationAt base (siteAt 10) none, observationAt base (siteAt 11) none,
   observationAt base (siteAt 12) none]

def equalTrace (base : Address) : List Observation :=
  [observationAt base (siteAt 13) none, observationAt base (siteAt 14) none]

def unequalTrace (base : Address) : List Observation :=
  [observationAt base (siteAt 15) none, observationAt base (siteAt 16) none]

def loopTrace (base a b target : Address) (l r : Nat → BitVec 8) : Nat → Nat → List Observation
  | _, 0 => equalTrace base
  | i, n + 1 => scanTrace base a b target i ++
    if l i = r i then advanceTrace base ++ loopTrace base a b target l r (i + 1) n
    else unequalTrace base

def callTrace (base a b target : Address) (m : LinuxMapping) : List Observation :=
  observationAt base (siteAt 0) none :: loopTrace base a b target
    (fun i => m.byteAt (a + BitVec.ofNat 64 i)) (fun i => m.byteAt (b + BitVec.ofNat 64 i)) 0 32

/-- The aligned compressed return at offset 56 fetches four bytes. Its final
two bytes are executable padding beyond the exact 58-byte symbol. -/
def executableExtent : Nat := 60
def entryAlignment : Nat := 4

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i, i < linkedBytes.length →
    mapping.byteAt (base + BitVec.ofNat 64 i) = linkedBytes[i]!

structure LinuxBoundary (mapping : LinuxMapping) (initial : Machine)
    (code leftInput rightInput targetInput : Region) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Preserves initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRAM : ∀ s, Preserves initial s → ∀ address width,
    (width = 2 ∨ width = 4) → Span code address width →
    OrdinaryRead mapping s address width (.InstructionFetch ())
  dataRAM : ∀ s, Preserves initial s → ∀ address,
    leftInput.Contains address ∨ rightInput.Contains address ∨ targetInput.Contains address →
    OrdinaryRead mapping s address 1 (.Load .Data)
  addressUnmasked : ∀ s, Preserves initial s → ∀ address,
    leftInput.Contains address ∨ rightInput.Contains address ∨ targetInput.Contains address →
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s
  status : ∃ status, initial.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  translation : ∀ s, Preserves initial s → ∃ mode,
    (translationMode .User).run s = .ok mode s
  executeGrant : ∀ address, code.Contains address → mapping.executable address
  readGrant : ∀ address, leftInput.Contains address ∨ rightInput.Contains address ∨ targetInput.Contains address → mapping.readable address

/-- A fetched and retired instruction from the pinned Sail model. Neither the
reference result nor any memory or register preservation is an assumption of
this relation. -/
inductive Replay (base : Address) : Machine → List Observation → Machine → Prop
  | done (s : Machine) : Replay base s [] s
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Replay base after tail final) :
      Replay base before (observe base site before :: tail) final

structure ReplayEnvironment (mapping : LinuxMapping) (initial : Machine) (base : Address)
    (leftInput rightInput targetInput : Region) : Prop where
  platform : LinuxBoundary mapping initial ⟨base, executableExtent⟩ leftInput rightInput targetInput
  image : ImageMapped mapping base
  valid : (⟨base, executableExtent⟩ : Region).Valid
  even : base.toNat % 2 = 0

def authorized (a b target : Region) (address : Address) : Prop :=
  a.Contains address ∨ b.Contains address ∨ target.Contains address

end Discv5.Model.Closer.RISCV64
