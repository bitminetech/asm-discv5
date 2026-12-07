import Models.Discv5LogDistanceARM64
import Reference.Discv5Bucket

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0x91012000, 0x97fff878, 0xf103c000, 0x9a9f8000, 0xa94573fb,
   0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .addSubImm .W64 .ADD .x0 .x0 72 false,
   .bl (-7712),
   .addSubImm .W64 .SUBS .x0 .x0 240 false,
   .condSelect .W64 .CSEL .x0 .x0 .xzr .HI,
   .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96),
   .ret .lr]

def program (base : Address) : Program := Program.ofWords base words
def target (base : Address) : Address := base - 7680
def resume (base : Address) : Address := base + 36
def callerCode (s : State) : Region := ⟨s.pc, 72⟩
def calleeCode (s : State) : Region := ⟨target s.pc, 64⟩
def stack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def localId (s : State) : Region := ⟨s.readReg64 .x0 + 72, 32⟩
def candidateId (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
def continuation (s : State) : Address := s.readReg64 .lr

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ index : Fin 18,
    let address := base + BitVec.ofNat 64 (4 * index.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧ memory.read32 address = words[index.val]!

/-- The caller owns the complete 96-byte stack frame. The only state data
  read by the bucket helper is the local node ID at byte offset 72. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : Discv5.LogDistance.ARM64.ImageLoaded (target s.pc) s.mem
  callerCodeValid : (callerCode s).Valid
  calleeCodeValid : (calleeCode s).Valid
  calleeBelow : 7680 ≤ s.pc.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  statePrefixValid : (s.readReg64 .x0).toNat + 104 ≤ 2^64
  localIdValid : (localId s).Valid
  candidateIdValid : (candidateId s).Valid
  localIdRead : ∀ i < 4, s.mem.canRead ((localId s).base + BitVec.ofNat 64 (8 * i)) 8 = true
  candidateIdRead : ∀ i < 4, s.mem.canRead ((candidateId s).base + BitVec.ofNat 64 (8 * i)) 8 = true
  stackSeparate : ∀ a, (stack s).Contains a → ¬(callerCode s).Contains a ∧
    ¬(calleeCode s).Contains a ∧ ¬(localId s).Contains a ∧ ¬(candidateId s).Contains a
  continuationAligned : (continuation s).toNat % 4 = 0
  continuationExec : s.mem.canExec (continuation s) 4 = true
  continuationOutsideStack : ∀ i < 4, ¬ (stack s).Contains (continuation s + BitVec.ofNat 64 i)
  continuationSeparate : ¬(callerCode s).Contains (continuation s) ∧
    ¬(calleeCode s).Contains (continuation s)

structure Access where
  pc : Address
  read : Option (Address × Nat) := none
  write : Option (Address × Nat) := none

def observe (s : State) : Instr → Access
  | .stp .W64 _ _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 16)⟩
  | .ldp .W64 false _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 16), none⟩
  | .ldr .W64 .X64 false _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 8), none⟩
  | _ => ⟨s.pc, none, none⟩

/-- Native retirement through the caller and the linked callee uses one shared
  memory. Execution stops at the original caller's continuation. -/
inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Access}
      (running : s.status = .Running) (inside : s.pc ≠ stop)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (rest : Replay base stop ((program base).evalInst i s) trace t) :
      Replay base stop s (observe s i :: trace) t

def logAccess (event : Discv5.LogDistance.ARM64.Access) : Access :=
  ⟨event.1, event.2, none⟩

end Discv5.Bucket.ARM64
