import Models.RISCV64MetadataFrame
import Models.Discv5ShellNowLinuxRISCV64
import Models.Discv5LoadBERISCV64Replay
import Models.Discv5ENREndpointRISCV64RAM
import Reference.Discv5ShellNow

noncomputable section

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)

abbrev Slot := Fin 18

def siteAt (i : Slot) : Site := sites[i.val]'(by exact i.isLt)
def sitePC (base : Address) (i : Slot) : Address := base + BitVec.ofNat 64 (siteAt i).offset

def userEnvCall (atPC : Address) : ExecutionResult :=
  .Trap (.User, ⟨.E_U_EnvCall (), none, none⟩, atPC)

def code (pc : Address) : Region := ⟨pc, 52⟩
def timespec (stack : Address) : Region := ⟨stack - 16#64, 16⟩

def pc (s : Machine) : Address := (s.regs.get? .PC).getD 0
def sp (s : Machine) : Address := (s.regs.get? .x2).getD 0
def link (s : Machine) : Address := (s.regs.get? .x1).getD 0

def volatile : Register → Bool
  | .x2 | .x5 | .x6 | .x7 | .x10 | .x11 | .x17 | .PC | .nextPC => true
  | _ => false

structure Kept (initial live : Machine) : Prop where
  registers : ∀ r, volatile r = false → live.regs.get? r = initial.regs.get? r
  tags : live.tags = initial.tags
  output : live.sailOutput = initial.sailOutput
  counter : live.cycleCount = initial.cycleCount
  choice : live.choiceState = initial.choiceState

structure Placement where
  executable : LinuxMapping
  backing : Address → Address
  ordinary : Address → Prop
  stackRead : Address → Prop
  stackWrite : Address → Prop

def Owned (place : Placement) (stack a : Address) : Prop :=
  ∃ v, (timespec stack).Contains v ∧ place.backing v = a

def Stable (place : Placement) (base : Address) (initial live : Machine) : Prop :=
  Kept initial live ∧ MetadataFrame place.ordinary initial live ∧
    ∀ v, (code base).Contains v → live.mem[(place.backing v).toNat]? = initial.mem[(place.backing v).toNat]?

def stackView (place : Placement) (s : Machine) : LinuxMapping :=
  {place.executable with
    byteAt := fun v => s.mem[(place.backing v).toNat]?.getD 0
    readable := place.stackRead}

structure LinuxRAMBoundary (place : Placement) (base stack : Address) (initial : Machine) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Stable place base initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s ∧
    (currentlyEnabled .Ext_M).run s = .ok true s ∧
    ∃ multiplyOnly, (currentlyEnabled .Ext_Zmmul).run s = .ok multiplyOnly s
  fetchRAM : ∀ s, Stable place base initial s → ∀ a w, (w = 2 ∨ w = 4) →
    Span (code base) a w → ReadAt place.executable s a (place.backing a) w (.InstructionFetch ())
  stackRAM : ∀ s, Stable place base initial s → ∀ a, Span (timespec stack) a 8 → a.toNat % 8 = 0 →
    ReadAt (stackView place s) s a (place.backing a) 8 (.Load .Data)
  fetchContiguous : ∀ a w, (w = 2 ∨ w = 4) → Span (code base) a w →
    ∀ i < w, place.backing (a + BitVec.ofNat 64 i) = place.backing a + BitVec.ofNat 64 i
  stackContiguous : ∀ a, Span (timespec stack) a 8 → a.toNat % 8 = 0 →
    ∀ i < 8, place.backing (a + BitVec.ofNat 64 i) = place.backing a + BitVec.ofNat 64 i
  ordinaryCode : ∀ v, (code base).Contains v → place.ordinary (place.backing v)
  ordinaryStack : ∀ v, (timespec stack).Contains v → place.ordinary (place.backing v)
  separate : ∀ a b, (timespec stack).Contains a → (code base).Contains b →
    place.backing a ≠ place.backing b
  distinctStack : ∀ a b, (timespec stack).Contains a → (timespec stack).Contains b →
    a ≠ b → place.backing a ≠ place.backing b
  fetchGrant : ∀ a, (code base).Contains a → place.executable.executable a
  readGrant : ∀ a, (timespec stack).Contains a → place.stackRead a
  writeGrant : ∀ a, (timespec stack).Contains a → place.stackWrite a
  unmasked : ∀ s, Stable place base initial s → ∀ a, (timespec stack).Contains a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  dataProfile : ∀ s, Stable place base initial s →
    ∃ status mode, s.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
      (translationMode .User).run s = .ok mode s

/-- Linux may complete an unsuccessful copy before reporting an error.
Each such write targets a byte of the same still-owned timespec buffer. -/
structure ClockCompletion where
  reply : Reply
  failureWrites : List (Fin 16 × BitVec 8)

def ClockCompletion.bytes (c : ClockCompletion) : List (Fin 16 × BitVec 8) :=
  match c.reply with
  | .error .. => c.failureWrites
  | .time t => List.ofFn fun i =>
    ⟨i, if i.val < 8 then t.seconds.extractLsb' (8 * i.val) 8
      else t.nanoseconds.extractLsb' (8 * (i.val - 8)) 8⟩

def clockWrites (place : Placement) (buffer : Address) (writes : List (Fin 16 × BitVec 8))
    (mem : Std.ExtHashMap Nat (BitVec 8)) : Std.ExtHashMap Nat (BitVec 8) :=
  writes.foldl (fun current (i, b) =>
    current.insert (place.backing (buffer + BitVec.ofNat 64 i.val)).toNat b) mem

/-- The sole environment transition, sampled once at the pinned U-mode trap.
The named contract is synchronous. Its write list fully accounts for user
memory effects, it leaves no outstanding lease, and all descriptors and
caller state other than the ABI result, PCs and that write list are preserved. -/
def completeClock (place : Placement) (buffer resume : Address) (c : ClockCompletion) (s : Machine) : Machine :=
  let bytes := clockWrites place buffer c.bytes s.mem
  put (put (put {s with mem := bytes} .x10 c.reply.status) .nextPC resume) .PC resume

def executeScalar : instruction → SailM ExecutionResult
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .LOAD (imm, src, dst, unsigned, width) => execute_LOAD imm src dst unsigned width
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
  | .DIV (rhs, lhs, dst, unsigned) => execute_DIV rhs lhs dst unsigned
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | .ECALL u => execute_ECALL u
  | _ => pure (.Illegal_Instruction ())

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

end Discv5.ShellNow.LinuxRISCV64
