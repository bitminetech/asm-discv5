import Models.Discv5OwnedKeyRISCV64
import Proofs.Discv5BucketRISCV64Boundary

noncomputable section

namespace Discv5.OwnedKey.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding pointer rightPointer link)

open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x10 | .x11 | .x12 |
    .x8 | .x9 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  nondeterminism : t.choiceState = s.choiceState

def Stable (placement : Placement) (initial current : Machine) : Prop :=
  Kept initial current ∧ RAMFrame placement.ordinary initial current

def InputCode (base : Address) (address : Address) : Prop :=
  (callerCode base).Contains address ∨ (calleeCode base).Contains address

def rowAddress (base : Address) (i : Nat) : Address :=
  (metadata base).base + BitVec.ofNat 64 (2 * i)

def keyByte (p : Placement) (s : Machine) (i : Nat) : BitVec 8 :=
  (view p s).byteAt (key s + BitVec.ofNat 64 i)

def result (p : Placement) (s : Machine) : Address := reference (keyByte p s) (keyLength s).toNat

def sliceLoaded (p : Placement) (s : Machine) (base : Address) (binding : Int × List UInt8) : Prop :=
  ∀ i < binding.2.length,
    (view p s).byteAt ((slice base binding).base + BitVec.ofNat 64 i) = binding.2[i]!.toBitVec

def InputData (s : Machine) (base a : Address) : Prop :=
  (input s).Contains a ∨ (metadata base).Contains a ∨ (names base).Contains a

/-- The Linux loader supplies stable code and constant mappings. Input and stack
are ordinary RAM, with exclusive physical backing for the stack's write grant.
Independent memory updates preserve protected translation metadata. -/
structure Boundary (placement : Placement) (initial : Machine) (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Stable placement initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRam : ∀ s, Stable placement initial s → ∀ addr width, (width = 2 ∨ width = 4) →
    (Span (callerCode base) addr width ∨ Span (calleeCode base) addr width) →
    ReadAt (view placement s) s addr (placement.physical addr) width (.InstructionFetch ())
  bytesRam : ∀ s, Stable placement initial s → ∀ addr, InputData initial base addr →
    ReadAt (view placement s) s addr (placement.physical addr) 1 (.Load .Data)
  stackReadRam : ∀ s, Stable placement initial s → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → ReadAt (view placement s) s addr (placement.physical addr) 8 (.Load .Data)
  stackWriteRam : ∀ s, Stable placement initial s → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite s addr (placement.physical addr)
  readAddress : ∀ s, Stable placement initial s → ∀ addr,
    InputData initial base addr ∨ (stack initial).Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s = .ok (.Virtaddr addr) s
  dataProfile : ∀ s, Stable placement initial s → ∃ status mode,
    s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run s = .ok mode s
  execGrant : ∀ addr, InputCode base addr → placement.executable addr
  readGrant : ∀ addr, InputData initial base addr ∨ (stack initial).Contains addr → placement.readable addr
  writeGrant : ∀ addr, (stack initial).Contains addr → placement.writable addr
  normal : ∀ addr, (stack initial).Contains addr → placement.ordinary (placement.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    placement.physical (addr + BitVec.ofNat 64 i) = placement.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, InputCode base a ∨ InputData initial base a →
    (stack initial).Contains b → placement.physical a ≠ placement.physical b
  distinct : ∀ a b, (stack initial).Contains a → (stack initial).Contains b →
    placement.physical a = placement.physical b → a = b

def Loaded (placement : Placement) (s : Machine) (base : Address) : Prop :=
  ∀ i < image.length, (view placement s).byteAt (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

structure Entry (placement : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  calleeValid : (calleeCode base).Valid
  calleeBelow : 0x3d50 ≤ base.toNat
  callerLoaded : Loaded placement s base
  calleeLoaded : Discv5.Model.ByteEqual.RISCV64.ImageMapped (view placement s) (target base)
  codeApart : (calleeCode base).Disjoint (callerCode base)
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 112 ≤ (stackPointer s).toNat
  stackApart : ∀ addr, (stack s).Contains addr → ¬ InputCode base addr ∧ ¬ InputData s base addr
  metadataLoaded : sliceLoaded placement s base metadataSlice
  namesLoaded : sliceLoaded placement s base namesSlice
  metadataValid : base.toNat + 126 ≤ 2^64
  keyReg : s.regs.get? .x10 = some (key s)
  lengthReg : s.regs.get? .x11 = some (keyLength s)
  inputValid : (input s).Valid
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : placement.executable (link s)
  linkApart : ¬ InputCode base (link s) ∧ ∀ i < 4, ¬ (stack s).Contains (link s + BitVec.ofNat 64 i)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  platform : Boundary placement s base

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
  | .STORE (imm, _, .Regidx 2, _) | .LOAD (imm, .Regidx 2, _, _, _) =>
    stackPointer s + imm.signExtend 64
  | .LOAD (imm, .Regidx 19, _, _, _) => (s.regs.get? .x19).getD 0 + imm.signExtend 64
  | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  observe pc site (effectiveAddress s site)

def childAccess (x : Discv5.Model.ByteEqual.RISCV64.Observation) : Access :=
  ⟨x.pc, x.fetches, x.data.map (fun address => (address, 1)), none⟩

inductive Replay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : Replay base stop s [] s
  | caller {s t u : Machine} {tail : List Access} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (observed s (base + BitVec.ofNat 64 site.offset) site :: tail) u
  | callee {s t u : Machine} {tail : List Access} (site : Discv5.LoadBE.RISCV64.Site)
      (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites)
      (pc : s.regs.get? .PC = some (target base + BitVec.ofNat 64 site.offset))
      (inside : target base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s =
        .ok (Discv5.Model.ByteEqual.RISCV64.fetchResult site.encoding) s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (Discv5.Model.ByteEqual.RISCV64.retireDecoded site.encoding.width site.instr).run s =
        .ok true t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (childAccess (Discv5.Model.ByteEqual.RISCV64.observe (target base) site s) :: tail) u

end Discv5.OwnedKey.RISCV64
