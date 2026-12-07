import Models.Discv5PrefixEqualRISCV64
import Models.RISCV64LinuxRAM

noncomputable section

namespace Discv5.Model.PrefixEqual.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding Site Machine)

def writable : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x13 | .x14 | .x15 | .x10 | .x11 | .x12 => true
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
def remaining (s : Machine) : Address := (s.regs.get? .x12).getD 0
def accumulated (s : Machine) : Address := (s.regs.get? .x6).getD 0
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

-- The fetch widths model Sail's word-aligned reads and halfword reads crossing a word boundary.
def granulesAt (address : Address) (encoding : Encoding) : List (Address × Nat) :=
  if is_aligned_vaddr (.Virtaddr address) 4 then [(address, 4)]
  else match encoding with
    | .compressed _ => [(address, 2)]
    | .base _ => [(address, 2), (address + 2#64, 2)]

structure Observation where
  pc : Address
  fetches : List (Address × Nat)
  data : Option Address

def siteAt (index : Fin 20) : Site := sites[index.val]'(by exact index.isLt)

def sitePC (base : Address) (index : Fin 20) : Address :=
  base + BitVec.ofNat 64 (siteAt index).offset

def observationAt (base : Address) (site : Site) (data : Option Address) : Observation :=
  let address := base + BitVec.ofNat 64 site.offset
  ⟨address, granulesAt address site.encoding, data⟩

def observe (base : Address) (site : Site) (s : Machine) : Observation :=
  observationAt base site (match site.scalar with
    | .LOAD (_, .Regidx source, _, _, _) => if source = 10#5 then some (left s) else some (right s)
    | _ => none)

def roundTrace (base a b : Address) : List Observation :=
  [observationAt base (siteAt 2) none, observationAt base (siteAt 3) (some a),
   observationAt base (siteAt 4) (some b), observationAt base (siteAt 5) none,
   observationAt base (siteAt 6) none, observationAt base (siteAt 7) none,
   observationAt base (siteAt 8) none, observationAt base (siteAt 9) none,
   observationAt base (siteAt 10) none]

def remainderTrace (base a b : Address) : List Observation :=
  [observationAt base (siteAt 12) (some a), observationAt base (siteAt 13) (some b),
   observationAt base (siteAt 14) none, observationAt base (siteAt 15) none,
   observationAt base (siteAt 16) none, observationAt base (siteAt 17) none]

def returnTrace (base a b : Address) (extra : Bool) : List Observation :=
  [observationAt base (siteAt 2) none, observationAt base (siteAt 11) none] ++
    (if extra then remainderTrace base a b else []) ++
    [observationAt base (siteAt 18) none, observationAt base (siteAt 19) none]

def loopTrace (base a b : Address) (extra : Bool) : Nat → List Observation
  | 0 => returnTrace base a b extra
  | n + 1 => roundTrace base a b ++ loopTrace base (a + 1#64) (b + 1#64) extra n

def callTrace (base a b : Address) (bits : Nat) : List Observation :=
  observationAt base (siteAt 0) none :: observationAt base (siteAt 1) none ::
    loopTrace base a b (bits % 8 != 0) (bits / 8)

def executableExtent : Nat := 60
def entryAlignment : Nat := 4

def ImageMapped (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i, i < linkedBytes.length →
    mapping.byteAt (base + BitVec.ofNat 64 i) = linkedBytes[i]!

structure LinuxBoundary (mapping : LinuxMapping) (initial : Machine)
    (code leftInput rightInput : Region) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Preserves initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRAM : ∀ s, Preserves initial s → ∀ address width,
    (width = 2 ∨ width = 4) → Span code address width →
    OrdinaryRead mapping s address width (.InstructionFetch ())
  dataRAM : ∀ s, Preserves initial s → ∀ address,
    leftInput.Contains address ∨ rightInput.Contains address →
    OrdinaryRead mapping s address 1 (.Load .Data)
  addressUnmasked : ∀ s, Preserves initial s → ∀ address,
    leftInput.Contains address ∨ rightInput.Contains address →
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s
  status : ∃ status, initial.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1
  translation : ∀ s, Preserves initial s → ∃ mode,
    (translationMode .User).run s = .ok mode s
  executeGrant : ∀ address, code.Contains address → mapping.executable address
  readGrant : ∀ address, leftInput.Contains address ∨ rightInput.Contains address → mapping.readable address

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
    (leftInput rightInput : Region) : Prop where
  platform : LinuxBoundary mapping initial ⟨base, executableExtent⟩ leftInput rightInput
  image : ImageMapped mapping base
  valid : (⟨base, executableExtent⟩ : Region).Valid
  aligned : base.toNat % entryAlignment = 0

def readableTail (a b : Address) (n : Nat) (leaseA leaseB : Region) : Prop :=
  ∀ i < n, (leaseA.Contains (a + BitVec.ofNat 64 i) ∨ leaseB.Contains (a + BitVec.ofNat 64 i)) ∧
    (leaseA.Contains (b + BitVec.ofNat 64 i) ∨ leaseB.Contains (b + BitVec.ofNat 64 i))

end Discv5.Model.PrefixEqual.RISCV64
