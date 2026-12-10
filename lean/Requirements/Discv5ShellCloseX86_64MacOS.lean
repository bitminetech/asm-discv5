import Models.Discv5ShellCloseX86_64MacOSImage
import Requirements.Discv5ShellCloseX86_64Linux
import Models.Discv5ShellNowX86_64MacOS
import Reference.Discv5ShellCloseMacOS

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable Owns closed slot release replace)
open Discv5.ShellClose.MacOS (Binding Completion Close pending contextBorrow reference peerMayReplace)
open Discv5.ShellNow.X86_64.MacOS (fetch)

structure Loader where
  closeAPI : Val
  binderAPI : Val
  binding : Binding

structure Grants where
  read : Val → Prop
  write : Val → Prop
  exec : Val → Prop

def context (s : Cpu) : Region := ⟨s.regs.rdi, 64⟩
def frame (s : Cpu) : Region := ⟨s.regs.rsp - 80, 80⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def segments (base : Val) : List (Val × List UInt8) :=
  [(base, mainImage), (stubPC base, stubImage), (helperPC base, helperImage), (commonPC base, commonImage)]

def code (base : Val) : List Region := (segments base).map fun (pc, bytes) => ⟨pc, bytes.length⟩

def loaderData (base : Val) : List Region := [⟨lazySlot base, 8⟩, ⟨binderSlot base, 8⟩]

def allowedRead (s : Cpu) : List Region := [context s, frame s, returnSlot s] ++ loaderData s.rip

def allowedWrite (s : Cpu) : List Region := [⟨s.regs.rdi, 8⟩, frame s, ⟨lazySlot s.rip, 8⟩]

/-- The loaded stub and helper implement the two-level libSystem binding.
The same import can already be resolved at entry or can be resolved by the
binder at the verified lazy-bind offset. -/
structure Entry (grants : Grants) (loader : Loader) (owned : Option Socket)
    (table : DescriptorTable) (s : Cpu) : Prop where
  loaded : ∀ pc bytes, (pc, bytes) ∈ segments s.rip → ∀ i < bytes.length,
    s.mem.read (pc + BitVec.ofNat 64 i) = bytes[i]!.toBitVec
  live : s.ms = none
  df : s.flags.df = false
  stackRoom : 80 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  contextAligned : s.regs.rdi.toNat % 8 = 0
  descriptor : s.mem.readSize .q s.regs.rdi = slot owned
  owns : Owns table owned
  stable : ∀ r ∈ code s.rip ++ allowedRead s, r.Valid
  distinct : (code s.rip ++ allowedRead s).Pairwise Region.Disjoint
  readGrant : ∀ r ∈ allowedRead s, ∀ a, r.Contains a → canonical a = true ∧ grants.read a
  writeGrant : ∀ r ∈ allowedWrite s, ∀ a, r.Contains a → canonical a = true ∧ grants.write a
  execGrant : ∀ r ∈ code s.rip, ∀ a, r.Contains a → canonical a = true ∧ grants.exec a
  closeTarget : s.mem.readSize .q (lazySlot s.rip) =
    loader.binding.address (helperPC s.rip) loader.closeAPI
  binderTarget : s.mem.readSize .q (binderSlot s.rip) = loader.binderAPI
  resumeSP : canonical (s.regs.rsp + 8) = true
  executableReturns : ∀ a ∈ [continuation s, loader.closeAPI, loader.binderAPI],
    canonical a = true ∧ grants.exec a ∧ ∀ r ∈ code s.rip, ¬ r.Contains a
  distinctReturns : [continuation s, loader.closeAPI, loader.binderAPI].Nodup

structure Registers where
  close : Discv5.ShellNow.X86_64.MacOS.Completion
  binder : Discv5.ShellNow.X86_64.MacOS.Completion

def closeReturn (regs : Registers) (c : Completion) (s : Cpu) : Cpu :=
  {regs.close with value := c.result.zeroExtend 64}.finish s

/-- Dyld consumes the two helper words, installs the named target in the
import slot, and tail-transfers with the fd argument and wrapper return in place. -/
def binderReturn (base : Val) (loader : Loader) (regs : Registers) (s : Cpu) : Cpu :=
  let call := {s with regs := {s.regs with rsp := s.regs.rsp + 8}}
  let finished := regs.binder.finish call
  {finished with
    rip := loader.closeAPI
    regs := {finished.regs with rdi := s.regs.rdi}
    mem := s.mem.writeSize .q (lazySlot base) loader.closeAPI}

inductive Operation where
  | resolve (index cookie slot : Val)
  | close (fd : Val)
  deriving DecidableEq

structure Observation where
  pc : Val
  width : Nat
  reads : List (Val × Nat)
  writes : List (Val × Nat)
  operation : Option Operation
  deriving DecidableEq

def observe (s : Cpu) (i : Instr) : Observation :=
  let nextPC := s.rip + BitVec.ofNat 64 i.len
  let memory := match i.op with
    | .push .q _ | .call (.rel _) => ([], [(s.regs.rsp - 8, 8)])
    | .pop .q _ | .ret => ([(s.regs.rsp, 8)], [])
    | .jmp (.indirect (.mem ea)) | .mov .q (.reg _) (.mem ea) => ([(ea.addr s nextPC, 8)], [])
    | .mov .q (.mem ea) _ => ([], [(ea.addr s nextPC, 8)])
    | _ => ([], [])
  ⟨s.rip, i.len, memory.1, memory.2, none⟩

def bindEvent (base : Val) (s : Cpu) : Observation :=
  ⟨s.rip, 0, [(s.regs.rsp, 16)], [(lazySlot base, 8)], some (.resolve bindIndex (loaderCookie base) (lazySlot base))⟩

def closeEvent (s : Cpu) : Observation :=
  ⟨s.rip, 0, [(s.regs.rsp, 8)], [], some (.close s.regs.rdi)⟩

def BindArguments (base : Val) (s : Cpu) : Prop :=
  s.mem.readSize .q s.regs.rsp = loaderCookie base ∧
  s.mem.readSize .q (s.regs.rsp + 8) = bindIndex

inductive Step (base stop : Val) (loader : Loader) (regs : Registers) (c : Completion) :
    Cpu → Observation → Cpu → Prop
  | instruction {s : Cpu} (site : Site)
      (live : s.ms = none) (before : s.rip ≠ stop)
      (pc : s.rip = site.address base) (fetched : fetch s site.width = site.bytes) :
      Step base stop loader regs c s (observe s site.opcode) (step site.opcode s)
  | bind {s : Cpu} (live : s.ms = none) (before : s.rip ≠ stop)
      (atBinder : s.rip = loader.binderAPI) (args : BindArguments base s) :
      Step base stop loader regs c s (bindEvent base s) (binderReturn base loader regs s)
  | close {s : Cpu} (live : s.ms = none) (before : s.rip ≠ stop)
      (atClose : s.rip = loader.closeAPI) (ret : s.mem.readSize .q s.regs.rsp = resume base) :
      Step base stop loader regs c s (closeEvent s) (closeReturn regs c s)

inductive Prefix (base stop : Val) (loader : Loader) (regs : Registers) (c : Completion) :
    Cpu → List Observation → Cpu → Prop
  | empty (s : Cpu) : Prefix base stop loader regs c s [] s
  | next {s t u : Cpu} {event : Observation} {tail : List Observation}
      (step : Step base stop loader regs c s event t) (suffix : Prefix base stop loader regs c t tail u) :
      Prefix base stop loader regs c s (event :: tail) u

def Returned (base stop : Val) (loader : Loader) (regs : Registers) (c : Completion)
    (s : Cpu) (events : List Observation) (t : Cpu) : Prop :=
  Prefix base stop loader regs c s events t ∧ t.rip = stop

def finds (event : Observation) : Option Val :=
  match event.operation with
  | some (.close fd) => some fd
  | _ => none

def nativeTable (table : DescriptorTable) (events : List Observation) : DescriptorTable :=
  (events.filterMap finds).foldl (fun current fd p => if p = fd then none else current p) table

def PeerByte (g : Grants) (s : Cpu) (a : Val) : Prop :=
  (∀ r ∈ code s.rip ++ allowedRead s, ¬ r.Contains a) ∧
  ¬ (Region.mk (continuation s) 1).Contains a ∧ g.write a

def patch (s : Cpu) (a : Val) (byte : BitVec 8) : Cpu :=
  {s with mem := Discv5.ShellClose.X86_64.Linux.patchMemory s.mem a byte}

def Granted (g : Grants) (s : Cpu) (event : Observation) : Prop :=
  (event.width ≠ 0 → ∃ r ∈ code s.rip, ∀ i < event.width,
    let a := event.pc + BitVec.ofNat 64 i
    r.Contains a ∧ canonical a = true ∧ g.exec a) ∧
  (∀ a width, (a,width) ∈ event.reads →
    ∃ r ∈ allowedRead s, ∀ i < width,
      r.Contains (a + BitVec.ofNat 64 i) ∧ canonical (a + BitVec.ofNat 64 i) = true ∧ g.read (a + BitVec.ofNat 64 i)) ∧
  (∀ a width, (a,width) ∈ event.writes →
    ∃ r ∈ allowedWrite s, ∀ i < width,
      r.Contains (a + BitVec.ofNat 64 i) ∧ canonical (a + BitVec.ofNat 64 i) = true ∧ g.write (a + BitVec.ofNat 64 i))

def ABI (s t : Cpu) : Prop :=
  t.regs.rsp = s.regs.rsp + 8 ∧
  (∀ r ∈ [GPR.rbx, .rbp, .r12, .r13, .r14, .r15], t.regs.get r = s.regs.get r) ∧
  t.flags.df = s.flags.df ∧ t.mxcsr &&& 0xffffffc0#32 = s.mxcsr &&& 0xffffffc0#32

def Delivered (owned : Option Socket) (table : DescriptorTable) (c : Completion)
    (events : List Observation) : Prop :=
  match owned with
  | none => events.filterMap finds = [] ∧ pending .idle = none ∧ contextBorrow .idle = []
  | some socket =>
    events.filterMap finds = [socket.fd] ∧
    Close .idle table (.issued socket) table ∧
    Close (.issued socket) table (.detached socket) (nativeTable table events) ∧
    Close (.detached socket) (nativeTable table events) (.returned socket c) (nativeTable table events) ∧
    pending (.returned socket c) = none ∧ (∀ stage, contextBorrow stage = [])

def PeerDescriptorOrder (owned : Option Socket) (table : DescriptorTable) (c : Completion)
    (before : List Observation) (fd : Val) (value : Option Nat) : Prop :=
  match owned with
  | none => nativeTable (replace table fd value) before = replace (nativeTable table before) fd value
  | some socket =>
    if (before.filterMap finds).isEmpty then
      (peerMayReplace (.issued socket) fd value →
        Owns (replace table fd value) (some socket) ∧
        release (replace table fd value) socket = replace (release table socket) fd value)
    else
      (peerMayReplace (.detached socket) fd value →
        Close (.detached socket) (replace (nativeTable table before) fd value)
          (.returned socket c) (replace (nativeTable table before) fd value) ∧
        (fd = socket.fd → replace (nativeTable table before) fd value socket.fd = value))

def SamePublic (loader other : Loader) (s u : Cpu) : Prop :=
  loader = other ∧ s.rip = u.rip ∧ s.regs.rsp = u.regs.rsp ∧ context s = context u ∧ continuation s = continuation u ∧
  s.mem.readSize .q s.regs.rdi = u.mem.readSize .q u.regs.rdi

def requirements : Requirements where
  image := image
  reference := ∀ g loader owned table regs c s t events, Entry g loader owned table s →
    Returned s.rip (continuation s) loader regs c s events t →
    let result := reference table owned
    t.regs.rax = result.status ∧ t.mem.readSize .q s.regs.rdi = result.slot ∧ nativeTable table events = result.table
  abi := ∀ g loader owned table regs c s t events, Entry g loader owned table s →
    Returned s.rip (continuation s) loader regs c s events t → ABI s t
  memorySafety := ∀ g loader owned table regs c s t events, Entry g loader owned table s →
    Returned s.rip (continuation s) loader regs c s events t →
    (∀ event ∈ events, Granted g s event) ∧
    (∀ a, (∀ r ∈ allowedWrite s, ¬ r.Contains a) → t.mem.read a = s.mem.read a)
  termination := ∀ g loader owned table regs c s, Entry g loader owned table s →
    ∃ t events, Returned s.rip (continuation s) loader regs c s events t ∧ events.length ≤ 31 ∧
      ∀ u other, Returned s.rip (continuation s) loader regs c s other u → u = t ∧ other = events
  concurrency := ∀ g loader owned table regs c s mid t before after, Entry g loader owned table s →
    Prefix s.rip (continuation s) loader regs c s before mid →
    Returned s.rip (continuation s) loader regs c mid after t →
    (∀ a byte, PeerByte g s a →
      Prefix s.rip (continuation s) loader regs c (patch s a byte) before (patch mid a byte) ∧
      Returned s.rip (continuation s) loader regs c (patch mid a byte) after (patch t a byte)) ∧
    (∀ fd value, PeerDescriptorOrder owned table c before fd value)
  publicTrace := ∀ g loader otherGrants nextLoader owned other table peerTable regs otherRegs c d s u t v events observed,
    Entry g loader owned table s → Entry otherGrants nextLoader other peerTable u → SamePublic loader nextLoader s u →
    Returned s.rip (continuation s) loader regs c s events t →
    Returned u.rip (continuation u) nextLoader otherRegs d u observed v → events = observed
  disclosure := ∀ g loader otherGrants nextLoader owned other table peerTable regs otherRegs c d s u t v events observed,
    Entry g loader owned table s → Entry otherGrants nextLoader other peerTable u → SamePublic loader nextLoader s u →
    Returned s.rip (continuation s) loader regs c s events t →
    Returned u.rip (continuation u) nextLoader otherRegs d u observed v → t.regs.rax = v.regs.rax
  timing := ∀ (cost : Observation → Nat) g loader otherGrants nextLoader owned other table peerTable regs otherRegs c d s u t v events observed,
    Entry g loader owned table s → Entry otherGrants nextLoader other peerTable u → SamePublic loader nextLoader s u →
    Returned s.rip (continuation s) loader regs c s events t →
    Returned u.rip (continuation u) nextLoader otherRegs d u observed v →
    (events.map cost).sum = (observed.map cost).sum
  effects := ∀ g loader owned table regs c s t events, Entry g loader owned table s →
    Returned s.rip (continuation s) loader regs c s events t →
    Delivered owned table c events ∧ (∀ stage, contextBorrow stage = []) ∧
    t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase

end Discv5.ShellClose.X86_64.MacOS
