import Models.Discv5CopyRISCV64
import Models.Discv5StoreBERISCV64RAM
import Models.Discv5LoadBERISCV64Replay
import Models.RISCV64RAMFrame

noncomputable section

namespace Discv5.Copy.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Encoding Site expand granulesAt)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM)

/-- Runtime projection of this task's mapped RAM. The physical and virtual
locations may differ; the target must keep their association stable. -/
structure Placement where
  physical : Address → Address
  executable : Address → Prop
  writable : Address → Prop
  readable : Address → Prop
  ordinary : Address → Prop

def virtualMemory (layout : Placement) (s : Machine) : Address → BitVec 8 :=
  fun a => (s.mem.get? (layout.physical a).toNat).getD 0

def codeView (layout : Placement) (s : Machine) : LinuxMapping :=
  ⟨virtualMemory layout s, layout.executable, layout.readable⟩

def WritableRegister : Register → Bool
  | .PC | .nextPC | .x5 | .x10 | .x11 | .x12 => true
  | _ => false

structure Kept (before after : Machine) : Prop where
  protectedRegisters : ∀ r, WritableRegister r = false → after.regs.get? r = before.regs.get? r
  tags : after.tags = before.tags
  effects : after.sailOutput = before.sailOutput
  counter : after.cycleCount = before.cycleCount
  choice : after.choiceState = before.choiceState

abbrev getPC (s : Machine) := (s.regs.get? .PC).getD 0
abbrev pointer (s : Machine) := (s.regs.get? .x10).getD 0
abbrev sourcePointer (s : Machine) := (s.regs.get? .x11).getD 0
abbrev count (s : Machine) := (s.regs.get? .x12).getD 0
abbrev link (s : Machine) := (s.regs.get? .x1).getD 0

def executeScalar : instruction → SailM ExecutionResult
  | .STORE (imm, rs2, rs1, width) => execute_STORE imm rs2 rs1 width
  | i => Discv5.LoadBE.RISCV64.executeScalar i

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
  read : Option Address
  write : Option Address

def observe (pc : Address) (site : Site) (dst src : Address) : Access :=
  ⟨pc, granulesAt pc site.encoding,
    (match site.scalar with
    | .LOAD _ => some src
    | _ => none),
    match site.scalar with
    | .STORE _ => some dst
    | _ => none⟩

def CodeLoaded (layout : Placement) (base : Address) (s : Machine) : Prop :=
  ∀ i : Fin imageBytes.length, virtualMemory layout s (base + BitVec.ofNat 64 i.val) = imageBytes[i.val]

/-- Stable U-mode code translation and write grants for an owned ordinary RAM output
span. Logical output locations are distinct and do not alias any executable byte.
This leaf's page tables, memory protection, and extension mode are supplied by its
caller/loader. The platform keeps page tables and other translation metadata outside
ordinary backing; the boundary requires byte agreement there throughout replay. -/
structure LinuxBoundary (layout : Placement) (initial : Machine)
    (code input output : Region) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Kept initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRAM : ∀ s, Kept initial s → RAMFrame layout.ordinary initial s → ∀ a width,
    (width = 2 ∨ width = 4) → Span code a width → a.toNat % width = 0 →
    ReadAt (codeView layout s) s a (layout.physical a) width (.InstructionFetch ())
  inputRAM : ∀ s, Kept initial s → RAMFrame layout.ordinary initial s → ∀ a, input.Contains a →
    ReadAt (codeView layout s) s a (layout.physical a) 1 (.Load .Data)
  addressUnmasked : ∀ s, Kept initial s → RAMFrame layout.ordinary initial s → ∀ a, input.Contains a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  dataProfile : ∀ s, Kept initial s → RAMFrame layout.ordinary initial s → ∃ status : Address, ∃ mode : SATPMode,
    s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  readGrant : ∀ a, input.Contains a → layout.readable a
  storeRAM : ∀ s, Kept initial s → RAMFrame layout.ordinary initial s → ∀ a, output.Contains a →
    OrdinaryByteWrite s a (layout.physical a)
  execGrant : ∀ a, code.Contains a → layout.executable a
  writeGrant : ∀ a, output.Contains a → layout.writable a
  codeOrdinary : ∀ a, code.Contains a → layout.ordinary (layout.physical a)
  inputOrdinary : ∀ a, input.Contains a → layout.ordinary (layout.physical a)
  outputOrdinary : ∀ a, output.Contains a → layout.ordinary (layout.physical a)
  disjoint : ∀ a b, code.Contains a → output.Contains b → layout.physical a ≠ layout.physical b
  buffersDisjoint : ∀ a b, input.Contains a → output.Contains b → layout.physical a ≠ layout.physical b
  distinct : ∀ a b, output.Contains a → output.Contains b → layout.physical a = layout.physical b → a = b

/-- Instructions retired through the pinned Sail fetch, decode, and instruction handlers. -/
inductive Retires (base : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : Retires base s [] s
  | next {before after final : Machine} {tail : List Access} (site : Site)
      (inImage : site ∈ sites) (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before =
        .ok (Discv5.LoadBE.RISCV64.Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (preserved : Kept before after)
      (rest : Retires base after tail final) :
      Retires base before (observe (base + BitVec.ofNat 64 site.offset) site (pointer before) (sourcePointer before) :: tail) final

def siteAt (i : Fin 8) : Site := sites[i.val]'(by exact i.isLt)

def event (base dst src : Address) (i : Fin 8) : Access :=
  observe (base + BitVec.ofNat 64 (siteAt i).offset) (siteAt i) dst src

def iterationTrace (base dst src : Address) : List Access :=
  [event base dst src 0, event base dst src 1, event base dst src 2,
    event base dst src 3, event base dst src 4, event base dst src 5, event base dst src 6]

def returnTrace (base : Address) : List Access := [event base 0 0 0, event base 0 0 7]

def publicTrace (base : Address) : Nat → Address → Address → List Access
  | 0, _, _ => returnTrace base
  | n + 1, dst, src => iterationTrace base dst src ++ publicTrace base n (dst + 1#64) (src + 1#64)

def inputBytes (layout : Placement) (s : Machine) : Nat → Address → List (BitVec 8)
  | 0, _ => []
  | n + 1, src => virtualMemory layout s src :: inputBytes layout s n (src + 1#64)

/-- Perform the memory effect in logical output order. Each virtual address is
translated to its caller-supplied mapped physical byte. -/
def outputMemory (layout : Placement) (s : Machine) (p : Address) : List (BitVec 8) → Machine
  | [] => s
  | b :: rest => outputMemory layout (patchRAM s (layout.physical p) b) (p + 1#64) rest

end Discv5.Copy.RISCV64
