import Models.Discv5RequestMessageRISCV64
import Models.Discv5MsgFinishRISCV64Boundary
import Requirements.Discv5StoreBERISCV64
import Requirements.Discv5RLPUIntRISCV64

noncomputable section

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)

abbrev Kept := MsgFinish.RISCV64.Kept
abbrev volatile := MsgFinish.RISCV64.volatile
abbrev Access := MsgFinish.RISCV64.Access

def Stable (p : Placement) (s t : Machine) : Prop :=
  Kept s t ∧ RAMFrame p.ordinary s t

def storeLayout (p : Placement) : StoreBE.RISCV64.Placement :=
  ⟨p.physical, p.executable, p.writable, p.ordinary⟩

def stackPointer (s : Machine) : Address := (s.regs.get? .x2).getD 0
def scratch (s : Machine) : Address := (s.regs.get? .x10).getD 0
def request (s : Machine) : Address := (s.regs.get? .x11).getD 0

def requestIdValue (p : Placement) (s : Machine) : Address := mappedBytes (view p s) (request s + 104#64) 8
def requestType (p : Placement) (s : Machine) : BitVec 8 := (view p s).byteAt (request s + 125#64)
def context (p : Placement) (s : Machine) : Address := mappedBytes (view p s) (scratch s + 8#64) 8
def sequence (p : Placement) (s : Machine) : Address := mappedBytes (view p s) (context p s + 104#64) 8
def distanceCount (p : Placement) (s : Machine) : Nat := ((view p s).byteAt (request s + 136#64)).toNat
def distanceAddress (s : Machine) (n : Nat) : Address := request s + BitVec.ofNat 64 (140 + 2 * n)
def distanceWord (p : Placement) (s : Machine) (n : Nat) : BitVec 16 :=
  mappedBytes (view p s) (distanceAddress s n) 2
def distances (p : Placement) (s : Machine) : List (BitVec 16) :=
  (List.range (distanceCount p s)).map (distanceWord p s)

def stack (s : Machine) : Region := ⟨stackPointer s - 112#64, 112⟩
def nested (s : Machine) : Region := ⟨stackPointer s - 224#64, 112⟩
def source (s : Machine) : Address := scratch s + BitVec.ofNat 64 MsgFinish.payloadOffset
def destination (s : Machine) : Address := scratch s + BitVec.ofNat 64 MsgFinish.messageOffset
def temporary (s : Machine) : Region := ⟨source s, 37⟩
def output (s : Machine) : Region := ⟨destination s, 1304⟩
def requestLoan (s : Machine) : Region := ⟨request s, 146⟩
def stateLoan (s : Machine) : Region := ⟨scratch s + 8#64, 8⟩
def sequenceLoan (p : Placement) (s : Machine) : Region := ⟨context p s + 104#64, 8⟩
def inputs (p : Placement) (s : Machine) : List Region := [requestLoan s, stateLoan s, sequenceLoan p s]
def owned (s : Machine) : List Region := [stack s, nested s, temporary s, output s]

def storeCode (base : Address) : Region := StoreBE.RISCV64.codeRegion (storeTarget base)
def uintCode (base : Address) : Region := RLPUInt.RISCV64.textRegion (uintTarget base)
def finishCode (base : Address) : Region := MsgFinish.RISCV64.callerCode (finishTarget base)
def headerCode (base : Address) : Region := MsgFinish.RISCV64.headerCode (finishTarget base)
def copyCode (base : Address) : Region := MsgFinish.RISCV64.copyCode (finishTarget base)
def code (base : Address) : List Region :=
  [callerCode base, storeCode base, uintCode base, finishCode base, headerCode base, copyCode base]

def inRegion (regions : List Region) (a : Address) : Prop := ∃ r ∈ regions, r.Contains a

def Loaded (p : Placement) (s : Machine) (base : Address) : Prop :=
  ∀ i < image.length, (view p s).byteAt (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

/-- The loader and target grant stable ordinary RAM at the exact backing
physical addresses. Writes are exclusive and do not alias any code, read loan,
or other owned byte. Non-ordinary physical bytes include page-table metadata. -/
structure Boundary (p : Placement) (initial : Machine) (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Kept initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRam : ∀ s, Stable p initial s → ∀ addr width, (width = 2 ∨ width = 4) →
    (∃ r ∈ code base, Span r addr width) →
    ReadAt (view p s) s addr (p.physical addr) width (.InstructionFetch ())
  readRam : ∀ s, Stable p initial s → ∀ addr width, (width = 1 ∨ width = 2 ∨ width = 8) →
    (∃ r ∈ inputs p initial ++ [stack initial, nested initial, temporary initial], Span r addr width) →
    addr.toNat % width = 0 →
    ReadAt (view p s) s addr (p.physical addr) width (.Load .Data)
  byteWriteRam : ∀ s, Stable p initial s → ∀ addr,
    (temporary initial).Contains addr ∨ (output initial).Contains addr →
    StoreBE.RISCV64.OrdinaryByteWrite s addr (p.physical addr)
  wordWriteRam : ∀ s, Stable p initial s → ∀ addr,
    (∃ r ∈ [stack initial, nested initial, output initial], Span r addr 8) → addr.toNat % 8 = 0 →
    OrdinaryWordWrite s addr (p.physical addr)
  readAddress : ∀ s, Stable p initial s → ∀ addr,
    inRegion (inputs p initial ++ [stack initial, nested initial, temporary initial]) addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run s = .ok (.Virtaddr addr) s
  dataProfile : ∀ s, Stable p initial s → ∃ status mode,
    s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s
  execGrant : ∀ addr, inRegion (code base) addr → p.executable addr
  readGrant : ∀ addr, inRegion (inputs p initial ++ [stack initial, nested initial, temporary initial]) addr →
    p.readable addr
  writeGrant : ∀ addr, inRegion (owned initial) addr → p.writable addr
  codeOrdinary : ∀ addr, inRegion (code base) addr → p.ordinary (p.physical addr)
  inputOrdinary : ∀ addr, inRegion (inputs p initial) addr → p.ordinary (p.physical addr)
  ownedOrdinary : ∀ addr, inRegion (owned initial) addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr width, (width = 2 ∨ width = 8) →
    (∃ r ∈ inputs p initial ++ owned initial, Span r addr width) →
    addr.toNat % width = 0 → ∀ i < width, p.physical (addr + BitVec.ofNat 64 i) =
      p.physical addr + BitVec.ofNat 64 i
  fixedBacking : ∀ a b, inRegion (code base ++ inputs p initial) a → inRegion (owned initial) b →
    p.physical a ≠ p.physical b
  ownedDistinct : ∀ a b, inRegion (owned initial) a → inRegion (owned initial) b →
    p.physical a = p.physical b → a = b

structure Entry (p : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  alignment : base.toNat % 4 = 0
  codeValid : ∀ r ∈ code base, r.Valid
  calleesBelow : 9424 ≤ base.toNat
  callerLoaded : Loaded p s base
  storeLoaded : StoreBE.RISCV64.CodeLoaded (storeLayout p) (storeTarget base) s
  uintLoaded : RLPUInt.RISCV64.CodeLoaded (storeLayout p) (uintTarget base) s
  finishLoaded : MsgFinish.RISCV64.Loaded p s (finishTarget base)
  headerLoaded : RLPHeader.RISCV64.CodeLoaded (storeLayout p) (MsgFinish.RISCV64.headerTarget (finishTarget base)) s
  copyLoaded : Copy.RISCV64.CodeLoaded (MsgFinish.RISCV64.layout p) (MsgFinish.RISCV64.copyTarget (finishTarget base)) s
  codeApart : (code base).Pairwise Region.Disjoint
  stableApart : ∀ r ∈ code base ++ inputs p s, ∀ w ∈ owned s, r.Disjoint w
  ownedApart : (owned s).Pairwise Region.Disjoint
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 224 ≤ (stackPointer s).toNat
  scratchReg : s.regs.get? .x10 = some (scratch s)
  requestReg : s.regs.get? .x11 = some (request s)
  scratchAligned : (scratch s).toNat % 8 = 0
  requestAligned : (request s).toNat % 8 = 0
  contextAligned : (context p s).toNat % 8 = 0
  scratchBound : (scratch s).toNat + MsgFinish.payloadOffset + 37 < 2^64
  inputValid : ∀ r ∈ inputs p s, r.Valid
  distanceFits : requestType p s ≠ 1#8 → distanceCount p s ≤ 3
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkApart : ¬inRegion (code base) (link s) ∧
    ∀ i < 4, ¬inRegion (owned s) (link s + BitVec.ofNat 64 i)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  platform : Boundary p s base

structure Frame (p : Placement) (s t : Machine) : Prop where
  stable : Stable p s t
  outside : ∀ addr, ¬(∃ a, inRegion (owned s) a ∧ addr = p.physical a) →
    t.mem.get? addr.toNat = s.mem.get? addr.toNat
  present : ∀ i < 13, (savedGpr s i).isSome = true → (savedGpr t i).isSome = true
  slots : ∀ r : Register, (s.regs.get? r).isSome = true → (t.regs.get? r).isSome = true

def effectiveAddress (s : Machine) (site : Site) : Address :=
  match site.scalar with
  | .STORE (imm, _, .Regidx 2, _) | .LOAD (imm, .Regidx 2, _, _, _) =>
    stackPointer s + imm.signExtend 64
  | .STORE (imm, _, .Regidx 18, _) => (s.regs.get? .x18).getD 0 + imm.signExtend 64
  | .STORE (imm, _, .Regidx 19, _) => (s.regs.get? .x19).getD 0 + imm.signExtend 64
  | .LOAD (imm, .Regidx 9, _, _, _) => (s.regs.get? .x9).getD 0 + imm.signExtend 64
  | .LOAD (imm, .Regidx 26, _, _, _) => (s.regs.get? .x26).getD 0 + imm.signExtend 64
  | .LOAD (imm, .Regidx 5, _, _, _) => (s.regs.get? .x5).getD 0 + imm.signExtend 64
  | _ => 0

def observed (s : Machine) (pc : Address) (site : Site) : Access :=
  MsgFinish.RISCV64.observe pc site (effectiveAddress s site)

inductive CallerReplay (base stop : Address) : Machine → List Access → Machine → Prop where
  | done (s : Machine) : CallerReplay base stop s [] s
  | step {s t u : Machine} {tail : List Access} (site : Site) (member : site ∈ sites)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : CallerReplay base stop t tail u) :
      CallerReplay base stop s (observed s (base + BitVec.ofNat 64 site.offset) site :: tail) u

end Discv5.RequestMessage.RISCV64
