import Models.Discv5IPFitsARM64

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline

def clobbered (r : BitVec 5) : Bool :=
  [0#5, 1, 2, 3, 4, 5, 6, 9, 10, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30].contains r

def ambient (s : State) : State :=
  {s with pc := 0, sp := 0, regs := RegFile.empty, mem := Memory.empty, pstate := PState.zero}

structure CoreFrame (s t : State) : Prop where
  ambient : ambient t = ambient s
  registers : ∀ r, clobbered r = false →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

def Nonvolatile (s t : State) : Prop :=
  ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

def Span (region : Region) (address : Address) (width : Nat) : Prop :=
  ∀ i < width, region.Contains (address + BitVec.ofNat 64 i)

def CodeGrant (s : State) (pc : Address) : Prop :=
  s.mem.canExec pc 4 = true ∧
    (Span (callerCode s) pc 4 ∨ Span (lanCode s) pc 4 ∨ Span (prefixCode s) pc 4)

def ReadGrant (s : State) (address : Address) (width : Nat) : Prop :=
  s.mem.canRead address width = true ∧
    (Span (contextLoan s) address width ∨ Span (candidateLoan s) address width ∨
      Span (policyLoan s) address width ∨ Span (tableLoan s) address width ∨ Span (stack s) address width)

def WriteGrant (s : State) (address : Address) (width : Nat) : Prop :=
  s.mem.canWrite address width = true ∧ Span (stack s) address width

def Granted (s : State) (event : Access) : Prop :=
  CodeGrant s event.pc ∧
    (∀ p n, event.read = some (p, n) → ReadGrant s p n) ∧
    (∀ p n, event.write = some (p, n) → WriteGrant s p n)

def TraceGranted (s : State) (trace : List Access) : Prop := ∀ event ∈ trace, Granted s event

/-- The public view contains addresses, arguments, policy words, and routing metadata
used by the admission check. It omits private stack contents, initial scratch
register values, and every table field except the slot tags and endpoint metadata. -/
structure PublicEq (left right : State) : Prop where
  pc : left.pc = right.pc
  sp : left.sp = right.sp
  returnPC : ARM64.returnPC left = ARM64.returnPC right
  context : ARM64.context left = ARM64.context right
  stateBase : ARM64.stateBase left = ARM64.stateBase right
  candidateBase : ARM64.candidateBase left = ARM64.candidateBase right
  policy : ARM64.policy left = ARM64.policy right
  candidate : endpoint left.mem (ARM64.candidateBase left) = endpoint right.mem (ARM64.candidateBase right)
  bucket : left.readReg64 .x2 = right.readReg64 .x2
  excluded : left.readReg64 .x3 = right.readReg64 .x3
  slots : ∀ i < slots, slot left i = slot right i

def loans (s : State) : List Region :=
  [callerCode s, lanCode s, prefixCode s, contextLoan s, candidateLoan s, policyLoan s, tableLoan s, stack s]

/-- A peer can share read leases. Each invocation exclusively owns its private stack,
and neither stack is writable over any other invocation's leases. -/
def SeparateInvocations (a b : State) : Prop :=
  (∀ loan ∈ loans a, loan.Disjoint (stack b)) ∧ (∀ loan ∈ loans b, loan.Disjoint (stack a))

def Touches (event : Access) (address : Address) : Prop :=
  (∃ i < 4, address = event.pc + BitVec.ofNat 64 i) ∨
    (∃ p width i, event.read = some (p, width) ∧ i < width ∧ address = p + BitVec.ofNat 64 i) ∨
    (∃ p width i, event.write = some (p, width) ∧ i < width ∧ address = p + BitVec.ofNat 64 i)

def NoPeerConflict (left right : Access) : Prop :=
  ∀ p width i, left.write = some (p, width) → i < width →
    ¬ Touches right (p + BitVec.ofNat 64 i)

def Completed (initial final : State) (trace : List Access) : Prop :=
  NativeReplay initial.pc (returnPC initial) initial trace final ∧ final.pc = returnPC initial

def PrivateFrame (initial final : State) : Prop :=
  (∀ a, ¬(stack initial).Contains a → final.mem.cells a = initial.mem.cells a) ∧
    ∀ a, final.mem.perm a = initial.mem.perm a

inductive TimingClass where
  | scalar | branch | call | ret | read | stackRead | stackWrite
  deriving DecidableEq

/-- The fixed public-latency model includes only the implemented scalar,
ordinary-memory, and control-flow instruction forms. -/
def timingClass : Instr → Option TimingClass
  | .moveWide .W64 .MOVZ _ _ _ | .logicalShift _ _ _ _ _ .LSL 0
  | .addSubImm _ _ _ _ _ false | .addSubShift .W64 _ _ _ _ .LSL 0
  | .logicalImm _ .AND _ _ _ | .bitfield .W64 .UBFM _ _ _ _
  | .condSelect .W64 .CSINC _ .xzr .xzr .NE | .dataProc2 .W32 .LSRV _ _ _ => some .scalar
  | .cbz _ _ _ _ | .bCond _ _ | .b _ => some .branch
  | .bl _ => some .call
  | .ret (.gpr 30) => some .ret
  | .ldr .W32 .B8 false _ _ | .ldr .W64 .X64 false _ _ => some .read
  | .ldp .W64 false _ _ _ => some .stackRead
  | .stp .W64 _ _ _ => some .stackWrite
  | _ => none

/-- CPU and ordinary-RAM latency are modeled by fetch, read, and write address costs
in a fixed public deployment context. Physical applicability requires the target
and execution environment to honor these operand-independent costs for the
selected forms. The architectural proof does not require FEAT_DIT or set DIT.
The model does not include speculation, interrupts, or physical leakage. -/
structure PublicTiming where
  fetchAndExecute : Address → Nat
  read : Address → Nat → Nat
  write : Address → Nat → Nat

def time (cost : PublicTiming) (trace : List Access) : Nat :=
  (trace.map fun e => cost.fetchAndExecute e.pc +
    (e.read.map (fun (a, n) => cost.read a n)).getD 0 +
    (e.write.map (fun (a, n) => cost.write a n)).getD 0).sum

/-- Executed instruction fetched at a trace index, with the actual intermediate
architectural state and the exact before/after replay segments. -/
def Retirement (initial final : State) (trace : List Access) (n : Nat) (within : n < trace.length)
    (current next : State) (op : Instr) : Prop :=
  ∃ head tail, head.length = n ∧ trace = head ++ trace[n] :: tail ∧
    NativeReplay initial.pc (returnPC initial) initial head current ∧
    NativeReplay initial.pc (returnPC initial) next tail final ∧
    current.status = .Running ∧ current.pc ≠ returnPC initial ∧
    (program initial.pc).fetchMem current.mem current.pc = some op ∧ observe current op = trace[n] ∧
    next = (program initial.pc).evalInst op current

/-- Loader and trusted caller establish the linked executable image, valid AAPCS64
entry, and ordinary little-endian memory. The caller borrows the context, policy,
candidate and routing table with stable readable mappings and bytes until the first
return. Concurrent calls may share these read loans. Each invocation owns a separate
96-byte writable stack, and peers cannot write its code, input or stack leases.
The environment retains the caller continuation and does not schedule callbacks
inside this helper. There are no pending external operations. The trusted caller
keeps private spills and clobberable registers private, controls invocation timing
and preparation, and discloses only the Boolean policy result and public view. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ s t trace, Entry s → Completed s t trace → t.readReg64 .x0 = result s
  abi := ∀ s t trace, Entry s → Completed s t trace →
    t.pc = returnPC s ∧ t.sp = s.sp ∧ t.status = .Running ∧ Nonvolatile s t ∧ CoreFrame s t
  memorySafety := ∀ s t trace, Entry s → Completed s t trace → TraceGranted s trace ∧ PrivateFrame s t
  termination := ∀ s, Entry s → ∃ t trace, Completed s t trace ∧
    trace.length ≤ 204 * slots + 96 ∧
    StepsUntil (program s.pc) (fun current => current.pc = returnPC s) s t ∧
    ∀ u events, Completed s u events → u = t ∧ events = trace
  concurrency := ∀ a b af bf left right, Entry a → Entry b → SeparateInvocations a b →
    Completed a af left → Completed b bf right →
    (∀ e ∈ left, ∀ f ∈ right, NoPeerConflict e f ∧ NoPeerConflict f e) ∧
    PrivateFrame a af ∧ PrivateFrame b bf
  publicTrace := ∀ a b af bf left right, Entry a → Entry b → PublicEq a b →
    Completed a af left → Completed b bf right → left = right ∧ af.pc = bf.pc
  disclosure := ∀ a b af bf left right, Entry a → Entry b → PublicEq a b →
    Completed a af left → Completed b bf right →
    left = right ∧ af.readReg64 .x0 = bf.readReg64 .x0 ∧ PrivateFrame a af ∧ PrivateFrame b bf
  timing := (∀ op, LinkedInstruction op → (timingClass op).isSome = true) ∧
    ∀ cost a b af bf left right, Entry a → Entry b → PublicEq a b →
    Completed a af left → Completed b bf right → time cost left = time cost right
  effects := ∀ s t trace, Entry s → Completed s t trace →
    ∀ n (within : n < trace.length), ∃ current next op, Retirement s t trace n within current next op ∧
      LinkedInstruction op ∧ (timingClass op).isSome = true

end Discv5.IPFits.ARM64
