import Models.RISCV64MetadataFrame
import Models.Discv5ShellNowLinuxRISCV64Registers
import Reference.Discv5ShellCloseLinux

namespace Discv5.ShellClose.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.ShellClose.Linux
open Discv5.LoadBE.RISCV64 (Site Machine)
open Discv5.ShellNow.LinuxRISCV64 (GPR Registers agrees setReg pc sp link)

def image : List UInt8 :=
  [0x83,0x32,0x05,0x00,0x7d,0x53,0x63,0x89,0x62,0x00,0x23,0x30,0x65,0x00,
   0x16,0x85,0x93,0x08,0x90,0x03,0x73,0x00,0x00,0x00,0x01,0x45,0x82,0x80]

def imageBytes : List (BitVec 8) := image.map UInt8.toBitVec

open Discv5.ShellNow.LinuxRISCV64 (r scalar li mv) in
def sites : List Site :=
  [scalar 0 0x00053283 (.LOAD (0, r 10, r 5, false, 8)),
   li 4 0x537d 6 (-1), scalar 6 0x00628963 (.BTYPE (18, r 6, r 5, .BEQ)),
   scalar 10 0x00653023 (.STORE (0, r 6, r 10, 8)), mv 14 0x8516 10 5,
   scalar 16 0x03900893 (.ITYPE (57, r 0, r 17, .ADDI)),
   scalar 20 0x00000073 (.ECALL ()), li 24 0x4501 10 0,
   ⟨26, .compressed 0x8082, .C_JR (r 1), .JALR (0, r 1, r 0)⟩]

abbrev Slot := Fin 9

def siteAt (i : Slot) : Site := sites[i.val]'(by exact i.isLt)
def sitePC (base : Address) (i : Slot) : Address := base + BitVec.ofNat 64 (siteAt i).offset

def code (base : Address) : Region := ⟨base, 28⟩
def context (a : Address) : Region := ⟨a, 64⟩
def socketRegion (a : Address) : Region := ⟨a, 8⟩
def input (s : Machine) : Address := (s.regs.get? .x10).getD 0

def executeScalar : instruction → SailM ExecutionResult
  | .STORE (imm, src, dst, width) => execute_STORE imm src dst width
  | i => Discv5.ShellNow.LinuxRISCV64.executeScalar i

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match Discv5.ShellNow.LinuxRISCV64.expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def prepare (width : Nat) (i : instruction) : SailM ExecutionResult := do
  let before ← get_arch_pc ()
  set_next_pc (before + BitVec.ofNat 64 width)
  executeLeaf i

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  match ← prepare width i with
  | .Retire_Success () => tick_pc (); pure true
  | _ => pure false

structure Placement where
  executable : LinuxMapping
  backing : Address → Address
  ordinary : Address → Prop
  readable : Address → Prop
  writable : Address → Prop

def contextView (place : Placement) (s : Machine) : LinuxMapping :=
  {place.executable with
    byteAt := fun v => s.mem[(place.backing v).toNat]?.getD 0
    readable := place.readable}

def found (place : Placement) (s : Machine) (origin : Address) : Address :=
  mappedBytes (contextView place s) origin 8

def volatile : Register → Bool
  | .PC | .nextPC | .x5 | .x6 | .x10 | .x17 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  output : t.sailOutput = s.sailOutput
  counter : t.cycleCount = s.cycleCount
  choice : t.choiceState = s.choiceState

def Stable (place : Placement) (base : Address) (initial live : Machine) : Prop :=
  Kept initial live ∧ MetadataFrame place.ordinary initial live ∧
    ∀ v, (code base).Contains v → live.mem[(place.backing v).toNat]? = initial.mem[(place.backing v).toNat]?

structure LinuxBoundary (place : Placement) (base origin : Address) (initial : Machine) : Prop where
  profile : ∀ s, Stable place base initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  user : initial.regs.get? .cur_privilege = some .User
  fetchRAM : ∀ s, Stable place base initial s → ∀ a w, (w = 2 ∨ w = 4) →
    Span (code base) a w → ReadAt place.executable s a (place.backing a) w (.InstructionFetch ())
  loadRAM : ∀ s, Stable place base initial s →
    ReadAt (contextView place s) s origin (place.backing origin) 8 (.Load .Data)
  storeRAM : ∀ s, Stable place base initial s →
    Discv5.ENREndpoint.RISCV64.OrdinaryWrite s origin (place.backing origin) 8
  unmasked : ∀ s, Stable place base initial s →
    (transform_effective_address (.Virtaddr origin) (.Load .Data)).run s = .ok (.Virtaddr origin) s
  dataProfile : ∀ s, Stable place base initial s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  ordinaryCode : ∀ v, (code base).Contains v → place.ordinary (place.backing v)
  ordinaryContext : ∀ v, (context origin).Contains v → place.ordinary (place.backing v)
  separate : ∀ a b, (context origin).Contains a → (code base).Contains b →
    place.backing a ≠ place.backing b
  noAlias : ∀ a b, (context origin).Contains a → (context origin).Contains b →
    place.backing a = place.backing b → a = b
  contiguous : ∀ i < 8, place.backing (origin + BitVec.ofNat 64 i) = place.backing origin + BitVec.ofNat 64 i
  execute : ∀ v, (code base).Contains v → place.executable.executable v
  readable : ∀ v, (context origin).Contains v → place.readable v
  writable : ∀ v, (context origin).Contains v → place.writable v

end Discv5.ShellClose.LinuxRISCV64
