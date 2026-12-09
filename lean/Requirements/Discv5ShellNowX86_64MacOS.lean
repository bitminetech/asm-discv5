import Models.Discv5ShellNowX86_64MacOS

namespace Discv5.ShellNow.X86_64.MacOS
open X86 Discv5.Baseline

structure Grants where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop

def readableRegion (base sp a : Val) : Prop :=
  (frame sp).Contains a ∨ (returnSlot sp).Contains a ∨ (importSlot base).Contains a

/-- The native System V entry and the eager named libSystem clock import.
The loader binds the GOT slot before entry and keeps the code and slot stable.
The synchronous API preserves callee-saved state and caller-owned memory. -/
structure Entry (g : Grants) (api : Val) (s : Cpu) : Prop where
  loaded : ∀ i < image.length, s.mem.read (s.rip + BitVec.ofNat 64 i) = image[i]!.toBitVec
  live : s.ms = none
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackLower : 16 ≤ s.regs.rsp.toNat
  codeValid : (text s.rip).Valid
  slotValid : (importSlot s.rip).Valid
  frameValid : (frame s.regs.rsp).Valid
  returnValid : (returnSlot s.regs.rsp).Valid
  slotValue : s.mem.readSize .q (importSlot s.rip).base = api
  frameSeparate : ∀ a, (frame s.regs.rsp).Contains a →
    ¬(text s.rip).Contains a ∧ ¬(importSlot s.rip).Contains a ∧ ¬(returnSlot s.regs.rsp).Contains a
  codeGrant : ∀ a, (text s.rip).Contains a → g.executable a ∧ canonical a = true
  readGrant : ∀ a, readableRegion s.rip s.regs.rsp a → g.readable a ∧ canonical a = true
  writeGrant : ∀ a, (frame s.regs.rsp).Contains a → g.writable a ∧ canonical a = true
  apiExecutable : canonical api = true ∧ g.executable api
  resumeSP : canonical (s.regs.rsp + 8) = true
  resume : canonical (continuation s) = true ∧ g.executable (continuation s)
  apiOutside : ¬(text s.rip).Contains api ∧ api ≠ continuation s
  returnOutside : ¬(text s.rip).Contains (continuation s)

def Granted (g : Grants) (api : Val) (s : Cpu) (e : Observation) : Prop :=
  (e.call = true → e.pc = api) ∧
  (e.call = false → ∀ i < e.width, let a := e.pc + BitVec.ofNat 64 i
    (text s.rip).Contains a ∧ g.executable a ∧ canonical a = true) ∧
  (∀ a n, e.read = some (a,n) → ∀ i < n, let p := a + BitVec.ofNat 64 i
    readableRegion s.rip s.regs.rsp p ∧ g.readable p ∧ canonical p = true) ∧
  (∀ a n, e.write = some (a,n) → ∀ i < n, let p := a + BitVec.ofNat 64 i
    (frame s.regs.rsp).Contains p ∧ g.writable p ∧ canonical p = true)

def Preserved (s t : Cpu) : Prop :=
  t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧
  (∀ r : GPR, r ∉ [.rax,.rcx,.rdx,.rsi,.rdi,.r8,.r9,.r10,.r11,.rsp] → t.regs.get r = s.regs.get r) ∧
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  (t.mxcsr &&& 0xffffffc0#32) = (s.mxcsr &&& 0xffffffc0#32)

def Frame (s t : Cpu) : Prop := ∀ a, ¬(frame s.regs.rsp).Contains a → t.mem.read a = s.mem.read a

def Peer (s : Cpu) (a : Val) : Prop :=
  ¬(text s.rip).Contains a ∧ ¬(importSlot s.rip).Contains a ∧
  ¬(frame s.regs.rsp).Contains a ∧ ¬(returnSlot s.regs.rsp).Contains a

def patch (s : Cpu) (a : Val) (b : BitVec 8) : Cpu := {s with mem := s.mem.write a b}

structure PublicEq (api otherAPI : Val) (s t : Cpu) (a b : Completion) : Prop where
  base : s.rip = t.rip
  stack : s.regs.rsp = t.regs.rsp
  link : continuation s = continuation t
  api : api = otherAPI
  value : a.value = b.value

def requirements : Requirements where
  image := image
  reference := ∀ g api c s t events, Entry g api s → Finished api c s t events →
    t.regs.rax = Discv5.ShellNow.System.reference (.macosNanoseconds c.value)
  abi := ∀ g api c s t events, Entry g api s → Finished api c s t events → Preserved s t
  memorySafety := ∀ g api c s t events, Entry g api s → Finished api c s t events →
    (∀ e ∈ events, Granted g api s e) ∧ Frame s t
  termination := ∀ g api c s, Entry g api s → ∃ t events, Finished api c s t events ∧ events.length ≤ 9 ∧
    (∀ other trace, Finished api c s other trace → other = t ∧ trace = events) ∧
    ∀ mid steps, Replay api (continuation s) c s steps mid → steps.length ≤ 9
  concurrency := ∀ g api c s t events, Entry g api s → Finished api c s t events →
    ∀ a b, Peer s a → ∃ after, Finished api c (patch s a b) after events ∧
      after.regs.rax = t.regs.rax ∧ after.regs.rsp = t.regs.rsp ∧
      ∀ p, after.mem.read p = (patch t a b).mem.read p
  publicTrace := ∀ left right api otherAPI c d a b af bf ta tb,
    Entry left api a → Entry right otherAPI b → PublicEq api otherAPI a b c d →
    Finished api c a af ta → Finished otherAPI d b bf tb → ta = tb
  disclosure := ∀ left right api otherAPI c d a b af bf ta tb,
    Entry left api a → Entry right otherAPI b → PublicEq api otherAPI a b c d →
    Finished api c a af ta → Finished otherAPI d b bf tb → af.regs.rax = bf.regs.rax
  timing := ∀ (cost : Observation → Nat) left right api otherAPI c d a b af bf ta tb,
    Entry left api a → Entry right otherAPI b → PublicEq api otherAPI a b c d →
    Finished api c a af ta → Finished otherAPI d b bf tb →
    ((ta.filter (fun e => !e.call)).map cost).sum = ((tb.filter (fun e => !e.call)).map cost).sum
  effects := ∀ g api c s t events, Entry g api s → Finished api c s t events →
    (events.filter (fun e => e.call)).length = 1 ∧
    t.regs.rax = Discv5.ShellNow.System.reference (.macosNanoseconds c.value)

end Discv5.ShellNow.X86_64.MacOS
