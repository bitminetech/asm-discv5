import Models.Discv5ItemUIntRISCV64
import Models.Discv5CopyRISCV64Replay
import Reference.Discv5ItemUInt

noncomputable section

namespace Discv5.ItemUInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement codeView virtualMemory)
open Discv5.LoadBE.RISCV64 (granulesAt)

def Encoding.loadEncoding : Encoding → Discv5.LoadBE.RISCV64.Encoding
  | .compressed v => .compressed v
  | .base v => .base v

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def WritableRegister : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 | .x11 | .x12 | .x17 | .x28 | .x29 => true
  | _ => false

structure Kept (before after : Machine) : Prop where
  protectedRegisters : ∀ r, WritableRegister r = false → after.regs.get? r = before.regs.get? r
  memory : after.mem = before.mem
  tags : after.tags = before.tags
  effects : after.sailOutput = before.sailOutput
  counter : after.cycleCount = before.cycleCount
  choice : after.choiceState = before.choiceState

abbrev getPC (s : Machine) := (s.regs.get? .PC).getD 0
abbrev pointer (s : Machine) := (s.regs.get? .x10).getD 0
abbrev inputValue (s : Machine) := (s.regs.get? .x12).getD 0
abbrev source (s : Machine) := (s.regs.get? .x11).getD 0
abbrev link (s : Machine) := (s.regs.get? .x1).getD 0

def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, rs, dst, op) => execute_ITYPE imm rs dst op
  | .BTYPE (imm, rs2, rs1, op) => execute_BTYPE imm rs2 rs1 op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .LOAD (imm, rs, dst, unsigned, width) => execute_LOAD imm rs dst unsigned width
  | .SHIFTIOP (amount, rs, dst, op) => execute_SHIFTIOP amount rs dst op
  | .RTYPE (rs2, rs1, dst, op) => execute_RTYPE rs2 rs1 dst op
  | .JALR (imm, rs, dst) => execute_JALR imm rs dst
  | _ => pure (.Illegal_Instruction ())

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeLeaf i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

structure Access where
  pc : Address
  granules : List (Address × Nat)
  read : Option (Address × Nat)

def observe (pc : Address) (site : Site) (s : Machine) : Access :=
  ⟨pc, granulesAt pc site.encoding.loadEncoding,
    (match site.scalar with
      | .LOAD (imm, .Regidx 12, _, _, 8) =>
        some (((s.regs.get? .x12).getD 0) + imm.signExtend 64, 8)
      | .LOAD (_, .Regidx 28, _, _, 1) => some (((s.regs.get? .x28).getD 0), 1)
      | _ => none)⟩

def CodeLoaded (layout : Placement) (base : Address) (s : Machine) : Prop :=
  ∀ i < Image.riscv64Bytes.length,
    virtualMemory layout s (base + BitVec.ofNat 64 i) = Image.riscv64Bytes[i]!

abbrev item (s : Machine) := (s.regs.get? .x11).getD 0

def siteAt (i : Fin 26) : Site := sites[i.val]'(by exact i.isLt)

def textRegion (base : Address) : Region := ⟨base, 80⟩

/-- The two mapped bytes after the 78-byte symbol allow one four-byte fetch at
the final aligned compressed return. Its decoder ignores those bytes. -/
structure FetchBoundary (layout : Placement) (initial : Machine) (base : Address) : Prop where
  codeAligned : base.toNat % 4 = 0
  codeExtent : (textRegion base).Valid
  profile : ∀ s, Kept initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRAM : ∀ s, Kept initial s → ∀ a width,
    (width = 2 ∨ width = 4) → Span (textRegion base) a width →
    ReadAt (codeView layout s) s a (layout.physical a) width (.InstructionFetch ())

abbrev scratch (s : Machine) := (s.regs.get? .x10).getD 0
abbrev status (s : Machine) := (s.regs.get? .x11).getD 0
abbrev kind (layout : Placement) (s : Machine) := mappedBytes (codeView layout s) (item s) 8
abbrev length (layout : Placement) (s : Machine) := mappedBytes (codeView layout s) (item s + 16#64) 8
abbrev payloadOffset (layout : Placement) (s : Machine) := mappedBytes (codeView layout s) (item s + 8#64) 8

def payloadAddress (layout : Placement) (s : Machine) : Address :=
  scratch s + 9408#64 + payloadOffset layout s

def readBytes (mapping : LinuxMapping) (address : Address) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => mapping.byteAt address :: readBytes mapping (address + 1#64) n

abbrev payload (layout : Placement) (s : Machine) :=
  readBytes (codeView layout s) (payloadAddress layout s) (length layout s).toNat

def result (layout : Placement) (s : Machine) : Option Address :=
  reference (if item s = 0#64 then none else some ⟨kind layout s, length layout s, payload layout s⟩)

def returnedValue (layout : Placement) (s : Machine) : Address :=
  if item s = 0#64 ∨ kind layout s ≠ 1#64 ∨ 8 < (length layout s).toNat then scratch s
  else (result layout s).getD 0

def returnedStatus (layout : Placement) (s : Machine) : Address :=
  if (result layout s).isSome then 1 else 0

def itemRegion (s : Machine) : Region := ⟨item s, 24⟩
def dataRegion (layout : Placement) (s : Machine) : Region :=
  ⟨payloadAddress layout s, (length layout s).toNat⟩

def parsedBytes (layout : Placement) (s : Machine) : Prop :=
  item s ≠ 0#64 ∧ kind layout s = 1#64 ∧ (length layout s).toNat ≤ 8

inductive DataGranted (layout : Placement) (s : Machine) : Address → Nat → Prop where
  | kind (live : item s ≠ 0#64) : DataGranted layout s (item s) 8
  | length (live : item s ≠ 0#64) (bytes : kind layout s = 1#64) :
      DataGranted layout s (item s + 16#64) 8
  | offset (parsed : parsedBytes layout s) : DataGranted layout s (item s + 8#64) 8
  | payload (parsed : parsedBytes layout s) (i : Nat) (within : i < (length layout s).toNat) :
      DataGranted layout s (payloadAddress layout s + BitVec.ofNat 64 i) 1

/-- User mode and ordinary readable RAM projections are loader and caller premises.
The descriptor is an aligned three-word Item produced by the RLP parser. Each grant
remains stable for the duration of the call, as do page-table and protection metadata. -/
structure Entry (layout : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  fetch : FetchBoundary layout s base
  loaded : CodeLoaded layout base s
  itemValue : s.regs.get? .x11 = some (item s)
  scratchValue : s.regs.get? .x10 = some (scratch s)
  itemAligned : item s ≠ 0#64 → (item s).toNat % 8 = 0
  itemExtent : item s ≠ 0#64 → (itemRegion s).Valid
  payloadExtent : parsedBytes layout s → (length layout s).toNat > 0 →
    (scratch s).toNat + 9408 + (payloadOffset layout s).toNat + (length layout s).toNat ≤ 2^64
  stack : ∃ stack, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  linkValue : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkOutside : ¬(textRegion base).Contains (link s)
  linkExecutable : layout.executable (link s)
  user : s.regs.get? .cur_privilege = some .User
  dataProfile : ∀ m, Kept s m → ∃ status : Address, ∃ mode : SATPMode,
    m.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run m = .ok mode m
  dataRAM : ∀ m, Kept s m → ∀ a width, DataGranted layout s a width →
    OrdinaryRead (codeView layout m) m a width (.Load .Data)
  addressUnmasked : ∀ m, Kept s m → ∀ a width, DataGranted layout s a width →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run m = .ok (.Virtaddr a) m
  executeGrant : ∀ a, (textRegion base).Contains a → layout.executable a
  dataGrant : ∀ a width, DataGranted layout s a width → ∀ i < width,
    layout.readable (a + BitVec.ofNat 64 i)

def event (base : Address) (index : Fin 26) (access : Option (Address × Nat) := none) : Access :=
  let site := siteAt index
  let pc := base + BitVec.ofNat 64 site.offset
  ⟨pc, granulesAt pc site.encoding.loadEncoding, access⟩

inductive Retires (base : Address) : Machine → List Access → Machine → Prop
  | done (s : Machine) : Retires base s [] s
  | next {before after final : Machine} {tail : List Access} (site : Site)
      (inImage : site ∈ sites) (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (kept : Kept before after)
      (rest : Retires base after tail final) :
    Retires base before (observe (base + BitVec.ofNat 64 site.offset) site before :: tail) final

end Discv5.ItemUInt.RISCV64
