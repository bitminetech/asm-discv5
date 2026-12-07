import Models.Discv5RLPUIntRISCV64
import Models.Discv5StoreBERISCV64Replay
import Reference.Discv5RLPUInt

noncomputable section

namespace Discv5.RLPUInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (Placement codeView virtualMemory OrdinaryByteWrite patchRAM outputMemory)
open Discv5.LoadBE.RISCV64 (granulesAt)

def Encoding.loadEncoding : Encoding → Discv5.LoadBE.RISCV64.Encoding
  | .compressed v => .compressed v
  | .base v => .base v

def Encoding.fetchResult : Encoding → FetchResult
  | .compressed word => .F_RVC word
  | .base word => .F_Base word

def WritableRegister : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x7 | .x10 | .x28 => true
  | _ => false

structure Kept (before after : Machine) : Prop where
  protectedRegisters : ∀ r, WritableRegister r = false → after.regs.get? r = before.regs.get? r
  tags : after.tags = before.tags
  effects : after.sailOutput = before.sailOutput
  counter : after.cycleCount = before.cycleCount
  choice : after.choiceState = before.choiceState

abbrev getPC (s : Machine) := (s.regs.get? .PC).getD 0
abbrev pointer (s : Machine) := (s.regs.get? .x10).getD 0
abbrev inputValue (s : Machine) := (s.regs.get? .x11).getD 0
abbrev link (s : Machine) := (s.regs.get? .x1).getD 0

def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, rs, dst, op) => execute_ITYPE imm rs dst op
  | .BTYPE (imm, rs2, rs1, op) => execute_BTYPE imm rs2 rs1 op
  | .STORE (imm, rs2, rs1, width) => execute_STORE imm rs2 rs1 width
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
  write : Option (Address × BitVec 8)

def observe (pc : Address) (site : Site) (dataAddr : Address) (byte : BitVec 8) : Access :=
  ⟨pc, granulesAt pc site.encoding.loadEncoding,
    match site.scalar with
    | .STORE _ => some (dataAddr, byte)
    | _ => none⟩

def CodeLoaded (layout : Placement) (base : Address) (s : Machine) : Prop :=
  ∀ i < Image.riscv64Bytes.length, virtualMemory layout s (base + BitVec.ofNat 64 i) = Image.riscv64Bytes[i]!

/-- Stable U-mode code translation and write grants for an owned ordinary RAM output
span. Logical output locations are distinct and do not alias any executable byte.
This leaf's page tables, memory protection, and extension mode are supplied by its
caller/loader. Page tables and other translation metadata have stable physical
backing outside the ordinary RAM that peers and the leaf can write. -/
structure LinuxBoundary (layout : Placement) (initial : Machine)
    (code output : Region) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Kept initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRAM : ∀ s, Kept initial s → RAMFrame layout.ordinary initial s → ∀ a width,
    (width = 2 ∨ width = 4) → Span code a width →
    ReadAt (codeView layout s) s a (layout.physical a) width (.InstructionFetch ())
  storeRAM : ∀ s, Kept initial s → RAMFrame layout.ordinary initial s → ∀ a, output.Contains a →
    OrdinaryByteWrite s a (layout.physical a)
  execGrant : ∀ a, code.Contains a → layout.executable a
  writeGrant : ∀ a, output.Contains a → layout.writable a
  codeOrdinary : ∀ a, code.Contains a → layout.ordinary (layout.physical a)
  outputOrdinary : ∀ a, output.Contains a → layout.ordinary (layout.physical a)
  disjoint : ∀ a b, code.Contains a → output.Contains b → layout.physical a ≠ layout.physical b
  distinct : ∀ a b, output.Contains a → output.Contains b → layout.physical a = layout.physical b → a = b


def siteAt (i : Fin 25) : Site := sites[i.val]'(by exact i.isLt)

def textRegion (base : Address) : Region := ⟨base, 76⟩

def result (s : Machine) : List (BitVec 8) := reference (inputValue s)
def output (s : Machine) : Region := ⟨pointer s, (result s).length⟩

/-- This linked entry is four-byte aligned, and the final RET is a compressed instruction
at +74. The Sail fetch footprint fits within the exact symbol. -/
structure Entry (layout : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  codeAligned : base.toNat % 4 = 0
  codeExtent : (textRegion base).Valid
  outputExtent : (output s).Valid
  pointerNoWrap : (output s).base.toNat + (output s).size < 2^64
  loaded : CodeLoaded layout base s
  pointerValue : s.regs.get? .x10 = some (pointer s)
  lengthValue : s.regs.get? .x11 = some (inputValue s)
  stack : ∃ stack, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  linkValue : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkOutside : ¬(textRegion base).Contains (link s)
  linkExecutable : layout.executable (link s)
  platform : LinuxBoundary layout s (textRegion base) (output s)

def event (base : Address) (index : Fin 25) (addr : Address := 0) (byte : BitVec 8 := 0) : Access :=
  observe (base + BitVec.ofNat 64 (siteAt index).offset) (siteAt index) addr byte

def storeValue (s : Machine) (site : Site) : BitVec 8 :=
  match site.scalar with
  | .STORE (_, .Regidx 5, _, _) => ((s.regs.get? .x5).getD 0).truncate 8
  | .STORE (_, .Regidx 11, _, _) => ((s.regs.get? .x11).getD 0).truncate 8
  | .STORE (_, .Regidx 28, _, _) => ((s.regs.get? .x28).getD 0).truncate 8
  | _ => 0

def applyWrite (layout : Placement) (s : Machine) (ev : Access) : Machine :=
  match ev.write with
  | none => s
  | some (addr, byte) => patchRAM s (layout.physical addr) byte

inductive Retires (layout : Placement) (base : Address) : Machine → List Access → Machine → Prop
  | done (s : Machine) : Retires layout base s [] s
  | next {before after final : Machine} {tail : List Access} (site : Site)
      (inImage : site ∈ sites) (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok site.encoding.fetchResult before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (kept : Kept before after)
      (memory : after.mem = (applyWrite layout before
        (observe (base + BitVec.ofNat 64 site.offset) site (pointer before) (storeValue before site))).mem)
      (rest : Retires layout base after tail final) :
    Retires layout base before
      (observe (base + BitVec.ofNat 64 site.offset) site (pointer before) (storeValue before site) :: tail) final

def countTrace (base : Address) (n : Nat) : List Access :=
  (List.replicate n [event base 12, event base 13, event base 14]).flatten

def writeTrace (base : Address) (value : BitVec 64) : Nat → Address → List Access
  | 0, _ => [event base 24]
  | n + 1, p =>
    [event base 19, event base 20, event base 21 p (Discv5.StoreBE.byteAt value n),
      event base 22, event base 23] ++ writeTrace base value n (p + 1#64)

def callTrace (s : Machine) (base : Address) : List Access :=
  let p := pointer s
  let value := inputValue s
  let byte := prefixByte value
  [event base 0] ++
    if value = 0#64 then [event base 1, event base 2 p byte, event base 3, event base 4]
    else [event base 5, event base 6] ++
      if value.toNat < 128 then [event base 7 p byte, event base 8, event base 9]
      else [event base 10, event base 11] ++ countTrace base (lengthBytes value) ++
        [event base 15, event base 16 p byte, event base 17, event base 18] ++
        writeTrace base value (lengthBytes value) (p + 1#64)

end Discv5.RLPUInt.RISCV64
