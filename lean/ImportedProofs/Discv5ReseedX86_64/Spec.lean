import ImportedProofs.Discv5ReseedX86_64.TraceSpec

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (memoryBytes32)

structure Result (s finished : Cpu) : Prop where
  live : finished.ms = none
  pc : finished.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : finished.regs.get .rsp = s.regs.get .rsp + 8#64
  rbx : finished.regs.get .rbx = s.regs.get .rbx
  rbp : finished.regs.get .rbp = s.regs.get .rbp
  r12 : finished.regs.get .r12 = s.regs.get .r12
  r13 : finished.regs.get .r13 = s.regs.get .r13
  r14 : finished.regs.get .r14 = s.regs.get .r14
  r15 : finished.regs.get .r15 = s.regs.get .r15
  digest : memoryBytes32 (byteView finished.mem) (stateKey s) =
    (Crypto.Reference.sha256 (message s)).2.map UInt8.toBitVec
  frame : PreservedOutside s.mem.read finished.mem.read (keyRegion s) (privateStack s)

def keyBytes (s : Cpu) : Array UInt8 :=
  Array.ofFn (fun i : Fin 32 => UInt8.ofBitVec (s.mem.read (stateKey s + BitVec.ofNat 64 i.val)))

def entropyBytes (s : Cpu) : Array UInt8 :=
  Array.ofFn (fun i : Fin 32 => UInt8.ofBitVec (s.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val)))

structure SerialExecution (base destination : Val) (branch : UInt32) (s finished : Cpu)
    (authority : Authority) (before call sha after : List Event) : Prop where
  intermediate : ∃ ready called,
    WrapperPath base branch s before (setup s) ∧
    WrapperPath base branch (setup s) call (child base destination s) ∧
    NativeSerial destination (child base destination s) called (message s) 88 authority sha ∧
    WrapperPath base branch called after ready ∧ ready = finished
  result : Result s finished

structure PublicInputs (left right : Cpu) : Prop where
  state : left.regs.get .rdi = right.regs.get .rdi
  entropy : left.regs.get .rsi = right.regs.get .rsi
  stack : left.regs.get .rsp = right.regs.get .rsp
  returnWord : left.mem.readSize .q (left.regs.get .rsp) =
    right.mem.readSize .q (right.regs.get .rsp)

def modeledTime (charge : Event → Nat) (before call sha after : List Event) : Nat :=
  ((before ++ call ++ sha ++ after).map charge).sum

def evaluateWrapper (base : Val) (branch : UInt32) : Nat → Cpu → Option (Cpu × List Event)
  | 0, s => some (s, [])
  | n+1, s => do
    guard (s.ms = none)
    let i ← fetch base branch s
    let accesses ← wrapperAccesses i s
    let (finished,tail) ← evaluateWrapper base branch n (X86.step i s)
    return (finished,(s.rip,i,accesses) :: tail)

def evaluate (base destination : Val) (branch : UInt32) (s : Cpu) :
    Option (Cpu × List Event × List Event × List Event × List Event) := do
  let (prepared,before) ← evaluateWrapper base branch 29 s
  let (childState,call) ← evaluateWrapper base branch 1 prepared
  let called ← returnAt destination (callSteps (message s).bytes.size) childState
  let (finished,after) ← evaluateWrapper base branch 8 called
  return (finished,before,call,callEvents destination childState (message s),after)

def Completed (base destination : Val) (branch : UInt32) (s finished : Cpu) (before call sha after : List Event) : Prop :=
  evaluate base destination branch s = some (finished,before,call,sha,after)

def abi (s out : Cpu) : Prop :=
  out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
  out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
  out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .rbp = s.regs.get .rbp ∧
  out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .r13 = s.regs.get .r13 ∧
  out.regs.get .r14 = s.regs.get .r14 ∧ out.regs.get .r15 = s.regs.get .r15

def keyOutput (s out : Cpu) : Prop :=
  memoryBytes32 (byteView out.mem) (stateKey s) =
    (Crypto.Reference.sha256 (message s)).2.map UInt8.toBitVec

end Discv5.Reseed.X86_64
