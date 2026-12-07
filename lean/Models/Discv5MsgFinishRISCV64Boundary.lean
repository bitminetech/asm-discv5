import Models.Discv5MsgFinishRISCV64
import Proofs.Discv5BucketRISCV64Boundary

noncomputable section

namespace Discv5.MsgFinish.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)

open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x10 | .x11 | .x12 | .x17 | .x28 |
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

def headerCode (base : Address) : Region := RLPHeader.RISCV64.textRegion (headerTarget base)
def copyCode (base : Address) : Region := Copy.RISCV64.codeRegion (copyTarget base)

def InputCode (base : Address) (address : Address) : Prop :=
  (callerCode base).Contains address ∨ (headerCode base).Contains address ∨ (copyCode base).Contains address

def layout (p : Placement) : Discv5.Copy.RISCV64.Placement :=
  ⟨p.physical, p.executable, p.writable, p.readable, p.ordinary⟩

def headerLayout (p : Placement) : StoreBE.RISCV64.Placement :=
  ⟨p.physical, p.executable, p.writable, p.ordinary⟩

def payload (p : Placement) (s : Machine) : List (BitVec 8) :=
  Copy.RISCV64.inputBytes (layout p) s (length s).toNat (source s)

def encoded (p : Placement) (s : Machine) : List (BitVec 8) := reference (kind s) (payload p s)
def input (s : Machine) : Region := ⟨source s, (length s).toNat⟩
def output (s : Machine) : Region :=
  ⟨destination s, fixedSize + 1 + (header (length s)).length + (length s).toNat⟩

/-- Executable text and source bytes use stable ordinary backing. The stack and
serialized output each own their bytes, separately from the source and all code.
Aligned word accesses use contiguous backing and exact Sail transactions. -/
structure Boundary (placement : Placement) (initial : Machine) (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Kept initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRam : ∀ s, Stable placement initial s → ∀ addr width, (width = 2 ∨ width = 4) →
    (Span (callerCode base) addr width ∨ Span (headerCode base) addr width ∨ Span (copyCode base) addr width) →
    ReadAt (view placement s) s addr (placement.physical addr) width (.InstructionFetch ())
  bytesRam : ∀ s, Stable placement initial s → ∀ addr, (input initial).Contains addr →
    ReadAt (view placement s) s addr (placement.physical addr) 1 (.Load .Data)
  stackReadRam : ∀ s, Stable placement initial s → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → ReadAt (view placement s) s addr (placement.physical addr) 8 (.Load .Data)
  stackWriteRam : ∀ s, Stable placement initial s → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite s addr (placement.physical addr)
  outputRam : ∀ s, Stable placement initial s → ∀ addr, (output initial).Contains addr →
    Discv5.StoreBE.RISCV64.OrdinaryByteWrite s addr (placement.physical addr)
  outputWordRam : ∀ s, Stable placement initial s → ∀ addr, Span (output initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite s addr (placement.physical addr)
  outputContiguous : ∀ addr, Span (output initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    placement.physical (addr + BitVec.ofNat 64 i) = placement.physical addr + BitVec.ofNat 64 i
  readAddress : ∀ s, Stable placement initial s → ∀ addr,
    (input initial).Contains addr ∨ (stack initial).Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s = .ok (.Virtaddr addr) s
  dataProfile : ∀ s, Stable placement initial s → ∃ status mode,
    s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run s = .ok mode s
  execGrant : ∀ addr, InputCode base addr → placement.executable addr
  readGrant : ∀ addr, (input initial).Contains addr ∨ (stack initial).Contains addr → placement.readable addr
  writeGrant : ∀ addr, (stack initial).Contains addr → placement.writable addr
  outputGrant : ∀ addr, (output initial).Contains addr → placement.writable addr
  inputOrdinary : ∀ addr, (input initial).Contains addr → placement.ordinary (placement.physical addr)
  codeOrdinary : ∀ addr, InputCode base addr → placement.ordinary (placement.physical addr)
  outputOrdinary : ∀ addr, (output initial).Contains addr → placement.ordinary (placement.physical addr)
  normal : ∀ addr, (stack initial).Contains addr → placement.ordinary (placement.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    placement.physical (addr + BitVec.ofNat 64 i) = placement.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, InputCode base a ∨ (input initial).Contains a ∨ (output initial).Contains a →
    (stack initial).Contains b → placement.physical a ≠ placement.physical b
  distinct : ∀ a b, (stack initial).Contains a → (stack initial).Contains b →
    placement.physical a = placement.physical b → a = b

  separateOutput : ∀ a b, InputCode base a ∨ (input initial).Contains a →
    (output initial).Contains b → placement.physical a ≠ placement.physical b
  outputDistinct : ∀ a b, (output initial).Contains a → (output initial).Contains b →
    placement.physical a = placement.physical b → a = b

def Loaded (placement : Placement) (s : Machine) (base : Address) : Prop :=
  ∀ i < image.length, (view placement s).byteAt (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

structure Entry (placement : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  headerValid : (headerCode base).Valid
  copyValid : (copyCode base).Valid
  calleesBelow : 8144 ≤ base.toNat
  callerLoaded : Loaded placement s base
  headerLoaded : RLPHeader.RISCV64.CodeLoaded (headerLayout placement) (headerTarget base) s
  copyLoaded : Copy.RISCV64.CodeLoaded (layout placement) (copyTarget base) s
  headerCallerApart : (headerCode base).Disjoint (callerCode base)
  copyCallerApart : (copyCode base).Disjoint (callerCode base)
  calleeApart : (headerCode base).Disjoint (copyCode base)
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 112 ≤ (stackPointer s).toNat
  stackApart : ∀ addr, (stack s).Contains addr → ¬ InputCode base addr ∧ ¬ (input s).Contains addr
  contextReg : s.regs.get? .x10 = some (scratch s)
  kindReg : s.regs.get? .x11 = some (kind s)
  endReg : s.regs.get? .x12 = some (source s + length s)
  sourceValid : (input s).Valid
  outputValid : (destination s).toNat + (output s).size < 2^64
  outputAligned : (destination s).toNat % 8 = 0
  lengthFits : fits (length s).toNat
  sourceOutputApart : (input s).Disjoint (output s)
  outputTextApart : ∀ addr, (output s).Contains addr → ¬ InputCode base addr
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
  | .STORE (imm, _, .Regidx 19, _) => (s.regs.get? .x19).getD 0 + imm.signExtend 64
  | .STORE (imm, _, .Regidx 10, _) => (s.regs.get? .x10).getD 0 + imm.signExtend 64
  | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  observe pc site (effectiveAddress s site)

def headerAccess (e : RLPHeader.RISCV64.Access) : Access :=
  ⟨e.pc, e.granules, none, e.write.map (fun w => (w.1, 1))⟩

def copyAccess (e : Copy.RISCV64.Access) : Access :=
  ⟨e.pc, e.granules, e.read.map (fun a => (a, 1)), e.write.map (fun a => (a, 1))⟩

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
  | header {s t u : Machine} {tail : List Access} (site : RLPHeader.RISCV64.Site)
      (member : site ∈ RLPHeader.RISCV64.sites)
      (pc : s.regs.get? .PC = some (headerTarget base + BitVec.ofNat 64 site.offset))
      (inside : headerTarget base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (RLPHeader.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (headerAccess (RLPHeader.RISCV64.observe
        (headerTarget base + BitVec.ofNat 64 site.offset) site (RLPHeader.RISCV64.pointer s)
        (RLPHeader.RISCV64.storeValue s site)) :: tail) u
  | copy {s t u : Machine} {tail : List Access} (site : Discv5.LoadBE.RISCV64.Site)
      (member : site ∈ Copy.RISCV64.sites)
      (pc : s.regs.get? .PC = some (copyTarget base + BitVec.ofNat 64 site.offset))
      (inside : copyTarget base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (Copy.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : Replay base stop t tail u) :
      Replay base stop s (copyAccess (Copy.RISCV64.observe
        (copyTarget base + BitVec.ofNat 64 site.offset) site (Copy.RISCV64.pointer s)
        (Copy.RISCV64.sourcePointer s)) :: tail) u

end Discv5.MsgFinish.RISCV64
