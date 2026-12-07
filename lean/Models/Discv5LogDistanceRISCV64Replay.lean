import Models.Discv5LogDistanceRISCV64
import Reference.Discv5LogDistance
import Models.RISCV64LinuxRAM

noncomputable section

namespace Discv5.LogDistance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- The only registers written by the modeled call, including the two PC fields used by Sail. -/
def WritableRegister : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 => true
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
abbrev rightPointer (s : Machine) := (s.regs.get? .x11).getD 0
abbrev indexReg (s : Machine) := (s.regs.get? .x5).getD 0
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
    (width = 2 ∨ width = 4) → Span code address width →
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


def siteAt (index : Fin 20) : Site := sites[index.val]'(by exact index.isLt)

def imageRegion (base : Address) : Region := ⟨base, Image.riscv64Bytes.length⟩

/-- An aligned compressed RET at offset 60 can be fetched by Sail as a 4-byte granule.
The last two bytes are supplied by the executable mapping and ignored by decoding. -/
def textRegion (base : Address) : Region := ⟨base, 64⟩
def byteLoan (addr : Address) : Region := ⟨addr, 32⟩

def imageByte (i : Nat) : BitVec 8 := Image.riscv64Bytes[i]!

def LoadedImage (mapping : LinuxMapping) (base : Address) : Prop :=
  ∀ i < Image.riscv64Bytes.length, mapping.byteAt (base + BitVec.ofNat 64 i) = imageByte i

/-- Expected bytes outside the symbol use the unchanged executable mapping. -/
def fetchByte (mapping : LinuxMapping) (base : Address) (i : Nat) : BitVec 8 :=
  if i < Image.riscv64Bytes.length then imageByte i else mapping.byteAt (base + BitVec.ofNat 64 i)

def fetchHalf (mapping : LinuxMapping) (base : Address) (i : Nat) : BitVec 16 :=
  fetchByte mapping base (i + 1) ++ fetchByte mapping base i

def idByte (mapping : LinuxMapping) (addr : Address) (i : Nat) : BitVec 8 :=
  mapping.byteAt (addr + BitVec.ofNat 64 i)

def differingByte (mapping : LinuxMapping) (a b : Address) (i : Nat) : BitVec 8 :=
  idByte mapping a i ^^^ idByte mapping b i

def nodePrefix (mapping : LinuxMapping) (addr : Address) (i : Nat) : (len : Nat) → BitVec (len * 8)
  | 0 => 0#0
  | n + 1 => (idByte mapping addr i ++ nodePrefix mapping addr (i + 1) n).setWidth ((n+1)*8)

def readNodeId (mapping : LinuxMapping) (addr : Address) : NodeId := nodePrefix mapping addr 0 32

def byteDistance (word : Nat → BitVec 8) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 =>
    if word i = 0#8 then byteDistance word (i + 1) n else 8 * n + bitLength (word i)

structure Entry (mapping : LinuxMapping) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  codeAlignment : base.toNat % 4 = 0
  codeExtent : (textRegion base).Valid
  leftExtent : (byteLoan (pointer s)).Valid
  rightExtent : (byteLoan (rightPointer s)).Valid
  image : LoadedImage mapping base
  left : s.regs.get? .x10 = some (pointer s)
  right : s.regs.get? .x11 = some (rightPointer s)
  stack : ∃ stack, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  linkValue : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkOutside : ¬ (textRegion base).Contains (link s)
  linkExecutable : mapping.executable (link s)
  platform : LinuxBoundary mapping s (textRegion base) (byteLoan (pointer s))
  rightPlatform : LinuxBoundary mapping s (textRegion base) (byteLoan (rightPointer s))

def event (base : Address) (index : Fin 20) (data : Address := 0) : Access :=
  let site := siteAt index
  observe (base + BitVec.ofNat 64 site.offset) site data

def scanTrace (base a b : Address) (i : Nat) : List Access :=
  [event base 1, event base 2 (a + BitVec.ofNat 64 i), event base 3,
    event base 4 (b + BitVec.ofNat 64 i), event base 5, event base 6]

def missTrace (base : Address) : List Access := [event base 7, event base 8, event base 9]
def zeroTrace (base : Address) : List Access := [event base 10, event base 11]
def shiftTrace (base : Address) : List Access := [event base 15, event base 16, event base 17]
def hitTrace (base : Address) (bits : Nat) : List Access :=
  [event base 12, event base 13, event base 14] ++
    (List.replicate bits (shiftTrace base)).flatten ++ [event base 18, event base 19]

def loopTrace (base a b : Address) (word : Nat → BitVec 8) : Nat → Nat → List Access
  | _, 0 => zeroTrace base
  | i, n + 1 =>
    scanTrace base a b i ++
      (if word i = 0#8 then missTrace base ++ loopTrace base a b word (i + 1) n
        else hitTrace base (bitLength (word i)))

def callTrace (mapping : LinuxMapping) (s : Machine) (base : Address) : List Access :=
  event base 0 :: loopTrace base (pointer s) (rightPointer s)
    (differingByte mapping (pointer s) (rightPointer s)) 0 32

def loadAddress (site : Site) (s : Machine) : Address :=
  match site.scalar with
  | .LOAD (_, .Regidx 6, _, _, _) => (s.regs.get? .x6).getD 0
  | .LOAD (_, .Regidx 7, _, _, _) => (s.regs.get? .x7).getD 0
  | _ => 0

/-- Every retired site uses the bytes fetched through the pinned Sail Linux RAM interface. -/
inductive Retires (base : Address) : Machine → List Access → Machine → Prop
  | done (s : Machine) : Retires base s [] s
  | next {before after final : Machine} {tail : List Access} (site : Site)
      (inImage : site ∈ sites) (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (preserved : EnvironmentSame before after)
      (rest : Retires base after tail final) :
    Retires base before (observe (base + BitVec.ofNat 64 site.offset) site (loadAddress site before) :: tail) final

end Discv5.LogDistance.RISCV64
