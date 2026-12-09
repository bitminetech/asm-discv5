import Models.Discv5ShellNowX86_64Linux

namespace Discv5.ShellNow.X86_64.Linux

open X86 Discv5.Baseline

structure Grants where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

def readableRegion (sp a : Val) : Prop :=
  (timespec sp).Contains a ∨ (returnSlot sp).Contains a

/-- Native long-mode SysV entry. The loader binds the exact image and the
caller loans the 24-byte stack frame, with a synchronous write lease for its
first sixteen bytes. Its ordinary RAM mapping excludes aliases between the
writable loan and the executable image or the live return word. The OS holds
the normal-user-mode completion and release obligations. -/
structure Entry (g : Grants) (s : Cpu) : Prop where
  loaded : ∀ i < image.length, s.mem.read (s.rip + BitVec.ofNat 64 i) = image[i]!.toBitVec
  live : s.ms = none
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackLower : 24 ≤ s.regs.rsp.toNat
  codeValid : (text s.rip).Valid
  frameValid : (frame s.regs.rsp).Valid
  returnSlotValid : (returnSlot s.regs.rsp).Valid
  frameSeparate : (text s.rip).Disjoint (frame s.regs.rsp)
  returnSeparate : (returnSlot s.regs.rsp).Disjoint (frame s.regs.rsp)
  codeGrant : ∀ a, (text s.rip).Contains a → g.executable a ∧ canonical a = true
  readGrant : ∀ a, readableRegion s.regs.rsp a → g.readable a ∧ canonical a = true
  writeGrant : ∀ a, (timespec s.regs.rsp).Contains a → g.writable a ∧ canonical a = true
  resumeSP : canonical (s.regs.rsp + 8) = true
  resume : canonical (continuation s) = true ∧ g.executable (continuation s)
  returnOutside : ¬(text s.rip).Contains (continuation s)

def Granted (g : Grants) (s : Cpu) (e : Observation) : Prop :=
  (∀ i < e.width, let a := e.pc + BitVec.ofNat 64 i
    (text s.rip).Contains a ∧ g.executable a ∧ canonical a = true) ∧
  (∀ a n, e.read = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    readableRegion s.regs.rsp b ∧ g.readable b ∧ canonical b = true) ∧
  (∀ a ∈ e.kernelWrites, (timespec s.regs.rsp).Contains a ∧ g.writable a ∧ canonical a = true)

def Preserved (s t : Cpu) : Prop :=
  t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  ∀ r : GPR, r ∉ [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r11, .rsp] → t.regs.get r = s.regs.get r

def Frame (s t : Cpu) : Prop :=
  ∀ a, ¬(timespec s.regs.rsp).Contains a → t.mem.read a = s.mem.read a

def Peer (s : Cpu) (a : Val) : Prop :=
  ¬(text s.rip).Contains a ∧ ¬(frame s.regs.rsp).Contains a ∧ ¬(returnSlot s.regs.rsp).Contains a

def patch (s : Cpu) (a : Val) (byte : BitVec 8) : Cpu := {s with mem := s.mem.write a byte}

def publicOperands (c : ClockCompletion) : Option (Val × Val) :=
  match c.reply with
  | .time v => some (v.seconds, v.nanoseconds)
  | .error .. => none

structure PublicEq (s t : Cpu) (a b : ClockCompletion) : Prop where
  base : s.rip = t.rip
  stack : s.regs.rsp = t.regs.rsp
  link : continuation s = continuation t
  operands : publicOperands a = publicOperands b
  offsets : a.writeOffsets = b.writeOffsets

/-- The cost of CPU instructions depends on their public trace and may depend
on the public x86 IMUL/DIV operands. Linux execution and waiting are outside
the instruction cost model. Scratch registers, flags and frame remain private. -/
def modeledCost (cost : Observation → Nat) (mul div : Val → Val → Nat)
    (c : ClockCompletion) (trace : List Observation) : Nat :=
  ((trace.filter (fun e => e.call.isNone)).map cost).sum +
    (match publicOperands c with
      | none => 0
      | some (seconds, nanos) => mul seconds 1000 + div nanos 1000000)

def Effects (s t : Cpu) (trace : List Observation) : Prop :=
  trace.filterMap Observation.call = [⟨228, 1, (timespec s.regs.rsp).base⟩] ∧
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def requirements : Requirements where
  image := Discv5.ShellNow.X86_64.Linux.image
  reference := ∀ g c s t events, Entry g s → Finished c s t events →
    t.regs.rax = Discv5.ShellNow.reference c.reply
  abi := ∀ g c s t events, Entry g s → Finished c s t events → Preserved s t
  memorySafety := ∀ g c s t events, Entry g s → Finished c s t events →
    (∀ event ∈ events, Granted g s event) ∧ Frame s t
  termination := ∀ g c s, Entry g s → ∃ t events, Finished c s t events ∧ events.length ≤ 17 ∧
    (∀ other trace, Finished c s other trace → other = t ∧ trace = events) ∧
    ∀ mid steps, Replay c s.rip s.regs.rsp (continuation s) s steps mid → steps.length ≤ 17
  concurrency := ∀ g c s t events, Entry g s → Finished c s t events →
    ∀ a b, Peer s a → ∃ after, Finished c (patch s a b) after events ∧
      after.regs.rax = t.regs.rax ∧ after.regs.rsp = t.regs.rsp ∧
      ∀ address, after.mem.read address = (patch t a b).mem.read address
  publicTrace := ∀ left right c d a b af bf ta tb, Entry left a → Entry right b → PublicEq a b c d →
    Finished c a af ta → Finished d b bf tb → ta = tb
  disclosure := ∀ left right c d a b af bf ta tb, Entry left a → Entry right b → PublicEq a b c d →
    Finished c a af ta → Finished d b bf tb → af.regs.rax = bf.regs.rax
  timing := ∀ cost mul div left right c d a b af bf ta tb,
    Entry left a → Entry right b → PublicEq a b c d → Finished c a af ta → Finished d b bf tb →
    modeledCost cost mul div c ta = modeledCost cost mul div d tb
  effects := ∀ g c s t events, Entry g s → Finished c s t events → Effects s t events

end Discv5.ShellNow.X86_64.Linux
