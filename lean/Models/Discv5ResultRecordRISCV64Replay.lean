import Models.Discv5ResultRecordRISCV64
import Models.RISCV64LinuxRAM
import Reference.Discv5ResultRecord

noncomputable section

namespace Discv5.Model.ResultRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding Site Machine)

def writable : Register → Bool
  | .PC | .nextPC | .x5 | .x10 | .x11 => true
  | _ => false

structure Preserves (initial final : Machine) : Prop where
  registers : ∀ register, writable register = false → final.regs.get? register = initial.regs.get? register
  memory : final.mem = initial.mem
  tags : final.tags = initial.tags
  output : final.sailOutput = initial.sailOutput
  counter : final.cycleCount = initial.cycleCount
  choice : final.choiceState = initial.choiceState

def pc (s : Machine) : Address := (s.regs.get? .PC).getD 0
def scratch (s : Machine) : Address := (s.regs.get? .x10).getD 0
def selected (s : Machine) : Address := (s.regs.get? .x11).getD 0
def link (s : Machine) : Address := (s.regs.get? .x1).getD 0

/-- Select the pinned scalar handlers used by the comparator. No OS,
floating-point, atomic or privileged instruction is part of this leaf. -/
def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, source, target, op) => execute_ITYPE imm source target op
  | .BTYPE (imm, source₂, source₁, op) => execute_BTYPE imm source₂ source₁ op
  | .LOAD (imm, source, target, unsigned, width) => execute_LOAD imm source target unsigned width
  | .UTYPE (imm, target, op) => execute_UTYPE imm target op
  | .RTYPE (source₂, source₁, target, op) => execute_RTYPE source₂ source₁ target op
  | .SHIFTIOP (amount, source, target, op) => execute_SHIFTIOP amount source target op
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
  data : Option (Address × Nat)

def siteAt (index : Fin 8) : Site := sites[index.val]'(by exact index.isLt)

def sitePC (base : Address) (index : Fin 8) : Address :=
  base + BitVec.ofNat 64 (siteAt index).offset

def observationAt (base : Address) (site : Site) (data : Option (Address × Nat)) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding, data⟩

def observe (base : Address) (site : Site) (s : Machine) : Observation :=
  observationAt base site (match site.scalar with
    | .LOAD (offset, .Regidx source, _, _, width) =>
      let address := if source = 10#5 then s.regs.get? .x10
        else if source = 5#5 then s.regs.get? .x5 else s.regs.get? .x11
      address.map (fun p => (p + offset.signExtend 64, width))
    | _ => none)

def executableExtent : Nat := 24

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < linkedBytes.length, mapping.byteAt (base + BitVec.ofNat 64 i) = linkedBytes[i]!

/-- Only granules the pinned Sail fetch can issue are leased. The entry
alignment fixes each instruction site's word-alignment class. -/
def FetchLease (mapping : LinuxMapping) (s : Machine) (base : Address) : Prop :=
  ∀ address width, (width = 2 ∨ width = 4) →
    Span ⟨base, executableExtent⟩ address width →
    OrdinaryRead mapping s address width (.InstructionFetch ())

open Discv5.Reference.ResultRecord

def stateBase (mapping : LinuxMapping) (s : Machine) : Address :=
  mappedBytes mapping (scratch s + 8#64) 8

def outcome (mapping : LinuxMapping) (s : Machine) : Address × Address :=
  access (fun a => mappedBytes mapping a 8) (scratch s) (selected s)

def callTrace (mapping : LinuxMapping) (s : Machine) : List Observation :=
  observationAt (pc s) (siteAt 0) none ::
  (if selected s = 0#64 then
    [observationAt (pc s) (siteAt 1) (some (scratch s + 8#64, 8)),
     observationAt (pc s) (siteAt 2) (some (stateBase mapping s + 184#64, 8)),
     observationAt (pc s) (siteAt 3) none, observationAt (pc s) (siteAt 4) none]
  else [observationAt (pc s) (siteAt 5) none,
    observationAt (pc s) (siteAt 6) (some (selected s + 136#64, 8)),
    observationAt (pc s) (siteAt 7) none])

def authorizes (first second : Region) (address : Address) (width : Nat) : Prop :=
  Span first address width ∨ Span second address width

structure LinuxBoundary (mapping : LinuxMapping) (initial : Machine)
    (base : Address) (context table : Region) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Preserves initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRAM : ∀ s, Preserves initial s → FetchLease mapping s base
  dataRAM : ∀ s, Preserves initial s → ∀ address width,
    (width = 1 ∨ width = 8) → authorizes context table address width →
    OrdinaryRead mapping s address width (.Load .Data)
  addressUnmasked : ∀ s, Preserves initial s → ∀ address width,
    authorizes context table address width →
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s
  status : ∃ status, initial.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  translation : ∀ s, Preserves initial s → ∃ mode,
    (translationMode .User).run s = .ok mode s
  executeGrant : ∀ address, (⟨base, executableExtent⟩ : Region).Contains address →
    mapping.executable address
  readGrant : ∀ address, context.Contains address ∨ table.Contains address → mapping.readable address

/-- Fetched and retired instructions in the pinned implementation. The
reference and preservation are conclusions of the proof. -/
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
    (context table : Region) : Prop where
  platform : LinuxBoundary mapping initial base context table
  image : ImageMapped mapping base
  valid : (⟨base, executableExtent⟩ : Region).Valid
  aligned : base.toNat % 4 = 0

end Discv5.Model.ResultRecord.RISCV64
