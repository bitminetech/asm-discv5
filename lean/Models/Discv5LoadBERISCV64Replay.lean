import Models.Discv5LoadBERISCV64
import Models.Discv5LoadBE
import Models.RISCV64LinuxRAM

noncomputable section

namespace Discv5.LoadBE.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- The only registers written by the modeled call, including the two PC fields used by Sail. -/
def WritableRegister : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x10 | .x11 => true
  | _ => false

structure EnvironmentSame (before after : Machine) : Prop where
  protectedRegisters : ∀ r, WritableRegister r = false → after.regs.get? r = before.regs.get? r
  memory : after.mem = before.mem
  tags : after.tags = before.tags
  effects : after.sailOutput = before.sailOutput
  counter : after.cycleCount = before.cycleCount
  choice : after.choiceState = before.choiceState

abbrev getPC (s : Machine) := (s.regs.get? .PC).getD 0
abbrev pointer (s : Machine) := (s.regs.get? .x10).getD 0
abbrev readLength (s : Machine) := (s.regs.get? .x11).getD 0
abbrev accumulator (s : Machine) := (s.regs.get? .x5).getD 0
abbrev link (s : Machine) := (s.regs.get? .x1).getD 0

/-- Only direct Sail handlers in this leaf are used. The generic dispatcher also contains
floating-point and platform-extension operations that are outside this scope. -/
def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, rs, dst, op) => execute_ITYPE imm rs dst op
  | .BTYPE (imm, rs2, rs1, op) => execute_BTYPE imm rs2 rs1 op
  | .LOAD (imm, rs, dst, unsigned, width) => execute_LOAD imm rs dst unsigned width
  | .SHIFTIOP (amount, rs, dst, op) => execute_SHIFTIOP amount rs dst op
  | .RTYPE (rs2, rs1, dst, op) => execute_RTYPE rs2 rs1 dst op
  | .JAL (imm, dst) => execute_JAL imm dst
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

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

/-- A trace records all instruction-ROM granules read by Sail and the sole possible data read. -/
structure Access where
  pc : Address
  granules : List (Address × Nat)
  data : Option Address

def granulesAt (pc : Address) (e : Encoding) : List (Address × Nat) :=
  if is_aligned_vaddr (.Virtaddr pc) 4 then [(pc, 4)]
  else match e with
    | .compressed _ => [(pc, 2)]
    | .base _ => [(pc, 2), (pc + 2#64, 2)]

def observe (pc : Address) (site : Site) (dataAddr : Address) : Access :=
  ⟨pc, granulesAt pc site.encoding,
    match site.scalar with
    | .LOAD _ => some dataAddr
    | _ => none⟩

/-- Linux user-mode loader and RAM interface. The loader supplies permissioned executable
pages and an independent byte loan. The platform's configured U-mode translation sees the
same pages across the call. A model of Linux paging is outside the isolated leaf; this contract
states the translation and RAM-backed read services that must be supplied by the deployment.

The CPU profile has compressed instructions enabled, user pointer masking disabled on
these addresses, and the landing-pad extension disabled for this task. No machine-mode
identity translation is assumed. -/
structure LinuxBoundary (mapping : LinuxMapping) (initial : Machine)
    (code input : Region) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, EnvironmentSame initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRAM : ∀ s, EnvironmentSame initial s → ∀ address width,
    (width = 2 ∨ width = 4) → Span code address width → address.toNat % width = 0 →
    OrdinaryRead mapping s address width (.InstructionFetch ())
  inputRAM : ∀ s, EnvironmentSame initial s → ∀ address,
    input.Contains address → OrdinaryRead mapping s address 1 (.Load .Data)
  addressUnmasked : ∀ s, EnvironmentSame initial s → ∀ address, input.Contains address →
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run s = .ok (.Virtaddr address) s
  dataProfile : ∀ s, EnvironmentSame initial s → ∃ status mode,
    s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  execGrant : ∀ a, code.Contains a → mapping.executable a
  readGrant : ∀ a, input.Contains a → mapping.readable a

def siteAt (index : Fin 10) : Site := sites[index.val]'(by exact index.isLt)

def textRegion (base : Address) : Region := ⟨base, Image.riscv64Bytes.length⟩

def byteLoan (input : Address) (n : Nat) : Region := ⟨input, n⟩

def imageByte (i : Nat) : BitVec 8 := Image.riscv64Bytes[i]!
def imageHalf (i : Nat) : BitVec 16 := imageByte (i + 1) ++ imageByte i

def LoadedImage (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < Image.riscv64Bytes.length, mapping.byteAt (base + BitVec.ofNat 64 i) = imageByte i

def inputBytes (mapping : LinuxMapping) (a : Address) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofBitVec (mapping.byteAt a) :: inputBytes mapping (a + 1#64) n

def lastByte (previous : Option (BitVec 64)) : List UInt8 → Option (BitVec 64)
  | [] => previous
  | head :: tail => lastByte (some (head.toBitVec.zeroExtend 64)) tail

structure ScratchResult (initial final : Machine) (bytes : List UInt8) : Prop where
  count : final.regs.get? .x11 = some 0#64
  resultWritten : final.regs.get? .x10 = some (pointer final)
  accumulator : final.regs.get? .x5 = final.regs.get? .x10
  octet : final.regs.get? .x6 = lastByte (initial.regs.get? .x6) bytes

/-- RV64 LP64D and Linux loader entry obligations. The code mapping is four-byte aligned
for this linked build. Input elements have no alignment requirement and no read is authorized
for an empty input. The leaf uses no F/D instructions or stack memory. -/
structure Entry (mapping : LinuxMapping) (s : Machine) (base : Address) (n : Nat) : Prop where
  pc : s.regs.get? .PC = some base
  codeAlignment : base.toNat % 4 = 0
  codeExtent : (textRegion base).Valid
  inputExtent : (byteLoan (pointer s) n).Valid
  image : LoadedImage mapping base
  count : s.regs.get? .x11 = some (BitVec.ofNat 64 n)
  address : s.regs.get? .x10 = some (pointer s)
  size : n ≤ 8
  stack : ∃ stack, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  linkValue : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkOutside : ¬ (textRegion base).Contains (link s)
  linkExecutable : mapping.executable (link s)
  platform : LinuxBoundary mapping s (textRegion base) (byteLoan (pointer s) n)

def roundSites : List (Fin 10) := [1, 2, 3, 4, 5, 6, 7]
def doneSites : List (Fin 10) := [1, 8, 9]

def roundTrace (base address : Address) : List Access :=
  roundSites.map fun index =>
    let site := siteAt index
    observe (base + BitVec.ofNat 64 site.offset) site address

def finishTrace (base : Address) : List Access :=
  doneSites.map fun index =>
    let site := siteAt index
    observe (base + BitVec.ofNat 64 site.offset) site 0

def loopTrace (base address : Address) : Nat → List Access
  | 0 => finishTrace base
  | n + 1 => roundTrace base address ++ loopTrace base (address + 1#64) n

def callTrace (base address : Address) (n : Nat) : List Access :=
  observe base (siteAt 0) address :: loopTrace base address n

/-- A fetched, decoded and retired instruction from the pinned Sail model, with no local
memory writes or changes to protected architectural state. -/
inductive Retires (base : Address) : Machine → List Access → Machine → Prop
  | done (s : Machine) : Retires base s [] s
  | next {before after final : Machine} {tail : List Access} (site : Site)
      (inImage : site ∈ sites) (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (preserved : EnvironmentSame before after)
      (rest : Retires base after tail final) :
      Retires base before (observe (base + BitVec.ofNat 64 site.offset) site (pointer before) :: tail) final

end Discv5.LoadBE.RISCV64
