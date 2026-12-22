import Models.RISCV64MetadataFrame
import Models.Discv5ShellClockRISCV64Linux
import Reference.Discv5ShellClockRISCV64Linux

noncomputable section

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite)

abbrev Slot := Fin 31

def siteAt (i : Slot) : Site := sites[i.val]'(by exact i.isLt)
def sitePC (base : Address) (i : Slot) : Address := base + BitVec.ofNat 64 (siteAt i).offset

def code (base : Address) : Region := ⟨base, 76⟩
def nestedBase (base : Address) : Address := base - 64#64
def nestedCode (base : Address) : Region := Discv5.ShellNow.LinuxRISCV64.code (nestedBase base)
def frame (stack : Address) : Region := ⟨stack - 64#64, 64⟩
def nestedFrame (stack : Address) : Region := Discv5.ShellNow.LinuxRISCV64.timespec (frame stack).base
def tick (out : Address) : Region := ⟨out, 40⟩
def entropy (out : Address) : Region := ⟨out + 8#64, 32⟩

def pc (s : Machine) : Address := (s.regs.get? .PC).getD 0
def sp (s : Machine) : Address := (s.regs.get? .x2).getD 0
def link (s : Machine) : Address := (s.regs.get? .x1).getD 0
def destination (s : Machine) : Address := (s.regs.get? .x10).getD 0

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x9 | .x10 | .x11 | .x12 | .x17
  | .x18 | .x19 | .x20 | .x21 | .x22 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  output : t.sailOutput = s.sailOutput
  counter : t.cycleCount = s.cycleCount
  choice : t.choiceState = s.choiceState

structure Placement where
  imageView : LinuxMapping
  backing : Address → Address
  ordinary : Address → Prop
  readable : Address → Prop
  writable : Address → Prop

def executable (base v : Address) : Prop :=
  (code base).Contains v ∨ (nestedCode base).Contains v

def borrowed (stack out v : Address) : Prop :=
  (frame stack).Contains v ∨ (nestedFrame stack).Contains v ∨ (tick out).Contains v

def Owns (p : Placement) (stack out a : Address) : Prop :=
  ∃ v, borrowed stack out v ∧ p.backing v = a

def CPUStable (p : Placement) (s t : Machine) : Prop :=
  Kept s t ∧ MetadataFrame p.ordinary s t

def Stable (p : Placement) (base : Address) (s t : Machine) : Prop :=
  CPUStable p s t ∧
    ∀ v, executable base v → t.mem[(p.backing v).toNat]? = s.mem[(p.backing v).toNat]?

def dataView (p : Placement) (s : Machine) : LinuxMapping :=
  {p.imageView with
    byteAt := fun v => s.mem[(p.backing v).toNat]?.getD 0
    readable := p.readable}

def nestedPlacement (p : Placement) : Discv5.ShellNow.LinuxRISCV64.Placement :=
  ⟨p.imageView, p.backing, p.ordinary, p.readable, p.writable⟩

/-- Caller-owned stack and output leases, plus a separate live executable
lease for the exact statically bound clock callee. Physical backing prevents
writable aliases into code or other bytes of the private frames. -/
structure RAMBoundary (p : Placement) (base stack out : Address) (initial : Machine) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, CPUStable p initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s ∧
    (currentlyEnabled .Ext_M).run s = .ok true s ∧
    ∃ multiplyOnly, (currentlyEnabled .Ext_Zmmul).run s = .ok multiplyOnly s
  fetch : ∀ s, CPUStable p initial s → ∀ a w, (w = 2 ∨ w = 4) →
    (Span (code base) a w ∨ Span (nestedCode base) a w) →
    (∀ i < w, s.mem[(p.backing (a + BitVec.ofNat 64 i)).toNat]? =
      initial.mem[(p.backing (a + BitVec.ofNat 64 i)).toNat]?) →
    ReadAt p.imageView s a (p.backing a) w (.InstructionFetch ())
  read : ∀ s, CPUStable p initial s → ∀ a, a.toNat % 8 = 0 →
    (Span (frame stack) a 8 ∨ Span (nestedFrame stack) a 8) →
    ReadAt (dataView p s) s a (p.backing a) 8 (.Load .Data)
  store : ∀ s, CPUStable p initial s → ∀ a, a.toNat % 8 = 0 →
    (Span (frame stack) a 8 ∨ Span (tick out) a 8) →
    OrdinaryWrite s a (p.backing a) 8
  fetchContiguous : ∀ a w, (w = 2 ∨ w = 4) →
    (Span (code base) a w ∨ Span (nestedCode base) a w) →
    ∀ i < w, p.backing (a + BitVec.ofNat 64 i) = p.backing a + BitVec.ofNat 64 i
  dataContiguous : ∀ a, a.toNat % 8 = 0 →
    (Span (frame stack) a 8 ∨ Span (nestedFrame stack) a 8 ∨ Span (tick out) a 8) →
    ∀ i < 8, p.backing (a + BitVec.ofNat 64 i) = p.backing a + BitVec.ofNat 64 i
  ordinaryCode : ∀ v, executable base v → p.ordinary (p.backing v)
  ordinaryData : ∀ v, borrowed stack out v → p.ordinary (p.backing v)
  codeSeparate : ∀ a b, borrowed stack out a → executable base b → p.backing a ≠ p.backing b
  dataDistinct : ∀ a b, borrowed stack out a → borrowed stack out b → a ≠ b → p.backing a ≠ p.backing b
  readGrant : ∀ v, (frame stack).Contains v ∨ (nestedFrame stack).Contains v → p.readable v
  writeGrant : ∀ v, borrowed stack out v → p.writable v
  execGrant : ∀ v, executable base v → p.imageView.executable v
  unmasked : ∀ s, CPUStable p initial s → ∀ a,
    (frame stack).Contains a ∨ (nestedFrame stack).Contains a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  dataProfile : ∀ s, CPUStable p initial s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s

def randomWrites (p : Placement) (buffer : Address) (reply : RandomReply)
    (mem : Std.ExtHashMap Nat (BitVec 8)) : Std.ExtHashMap Nat (BitVec 8) :=
  reply.bytes.zipIdx.foldl
    (fun current (b, i) => current.insert (p.backing (buffer + BitVec.ofNat 64 i)).toNat b.toBitVec) mem

/-- The actual synchronous Linux getrandom continuation. Each published
byte belongs to the named entropy buffer, and the OS returns the lease
before the caller executes its next instruction. -/
def completeRandom (p : Placement) (buffer resume : Address) (reply : RandomReply) (s : Machine) : Machine :=
  let written := {s with mem := randomWrites p buffer reply s.mem}
  put (put (put written .x10 reply.status) .nextPC resume) .PC resume

def executeScalar : instruction → SailM ExecutionResult
  | .JAL (offset, dst) => execute_JAL offset dst
  | .STORE (off, src, dst, width) => execute_STORE off src dst width
  | i => Discv5.ShellNow.LinuxRISCV64.executeScalar i

def executeLeaf (i : instruction) : SailM ExecutionResult :=
  match expand i with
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

end Discv5.ShellClock.RISCV64.Linux
