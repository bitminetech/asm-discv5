import Models.Discv5ShellClockX86_64MacosImage
import Requirements.Discv5ShellNowX86_64MacOS

namespace Discv5.ShellClock.X86_64.Macos
open X86 Discv5.Baseline

/-- Synchronous macOS RNG completion. The OS may write the bounded entropy
prefix and may clobber the ordinary volatile state. -/
structure RandomCompletion where
  status : BitVec 32
  bytes : List UInt8
  bounded : bytes.length ≤ 32
  successComplete : status = 0 → bytes.length = 32
  rcx : Val
  rdx : Val
  r8 : Val
  r9 : Val
  r10 : Val
  r11 : Val
  flags : Flags
  vectors : Xmms
  mxcsr : BitVec 32
  mmx : Mmxs
  rsi : Val
  rdi : Val

def RandomCompletion.writeEntropy (c : RandomCompletion) (dest : Val) (m : Mem) : Mem :=
  c.bytes.zipIdx.foldl (fun data (byte, i) => data.write (dest + BitVec.ofNat 64 i) byte.toBitVec) m

def RandomCompletion.finish (c : RandomCompletion) (s : Cpu) : Cpu :=
  {s with
    rip := s.mem.readSize .q s.regs.rsp
    regs := {s.regs with
      rax := c.status.zeroExtend 64
      rcx := c.rcx, rdx := c.rdx, rsi := c.rsi, rdi := c.rdi, r8 := c.r8, r9 := c.r9, r10 := c.r10, r11 := c.r11
      rsp := s.regs.rsp + 8}
    flags := {c.flags with df := s.flags.df}
    xmm := c.vectors
    mxcsr := (s.mxcsr &&& 0xffffffc0#32) ||| (c.mxcsr &&& 0x3f#32)
    mmx := c.mmx
    mem := c.writeEntropy s.regs.rdi s.mem}

def text (base : Val) : Region := ⟨base, image.length⟩
def childBase (base : Val) : Val := base - 32#64
def childText (base : Val) : Region := ⟨childBase base, Discv5.ShellNow.X86_64.MacOS.image.length⟩
def rngThunk (base : Val) : Region := ⟨base + 0x639#64, importImage.length⟩
def rngSlot (base : Val) : Region := ⟨base + 0x8c20#64, 8⟩
def clockSlot (base : Val) : Region := Discv5.ShellNow.X86_64.MacOS.importSlot (childBase base)
def frame (sp : Val) : Region := ⟨sp - 64#64, 64⟩
def childFrame (sp : Val) : Region := ⟨sp - 80#64, 16⟩
def output (s : Cpu) : Val := s.regs.rdi
def tick (s : Cpu) : Region := ⟨output s, 40⟩
def returnSlot (sp : Val) : Region := ⟨sp, 8⟩
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def fetched (s : Cpu) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofNat (s.mem.read (s.rip + BitVec.ofNat 64 i)).toNat)

def CallPermitted (s : Cpu) (dest : Val) : Prop :=
  s.regs.rdi = dest + 8 ∧ s.regs.rsi = 32

open Discv5.ShellNow.X86_64.MacOS (Grants)

/-- Distinct executable spans and load-time-resolved named import slots are
established by the linked artifact and loader, not guessed by a replay. -/
structure Entry (g : Grants) (clockAPI rngAPI : Val) (s : Cpu) : Prop where
  main : ∀ i < image.length, s.mem.read (s.rip + BitVec.ofNat 64 i) = image[i]!.toBitVec
  child : ∀ i < Discv5.ShellNow.X86_64.MacOS.image.length,
    s.mem.read (childBase s.rip + BitVec.ofNat 64 i) = Discv5.ShellNow.X86_64.MacOS.image[i]!.toBitVec
  rngImport : ∀ i < importImage.length,
    s.mem.read ((rngThunk s.rip).base + BitVec.ofNat 64 i) = importImage[i]!.toBitVec
  live : s.ms = none
  codeRoom : 32 ≤ s.rip.toNat
  stackRoom : 80 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  valid : ∀ r ∈ [text s.rip, childText s.rip, rngThunk s.rip, rngSlot s.rip,
      clockSlot s.rip, frame s.regs.rsp, childFrame s.regs.rsp,
      tick s, returnSlot s.regs.rsp], r.Valid
  stable : ∀ r ∈ [frame s.regs.rsp, childFrame s.regs.rsp, tick s],
    ∀ c ∈ [text s.rip, childText s.rip, rngThunk s.rip, rngSlot s.rip,
      clockSlot s.rip], c.Disjoint r
  callerChildApart : (text s.rip).Disjoint (childText s.rip)
  frameChildApart : (frame s.regs.rsp).Disjoint (childFrame s.regs.rsp)
  tickFrameApart : (tick s).Disjoint (frame s.regs.rsp)
  tickChildApart : (tick s).Disjoint (childFrame s.regs.rsp)
  returnApart : ∀ r ∈ [frame s.regs.rsp, childFrame s.regs.rsp, tick s], (returnSlot s.regs.rsp).Disjoint r
  codeApart : ∀ r ∈ [text s.rip, childText s.rip], r.Disjoint (rngThunk s.rip)
  clockValue : s.mem.readSize .q (clockSlot s.rip).base = clockAPI
  rngValue : s.mem.readSize .q (rngSlot s.rip).base = rngAPI
  codeGrant : ∀ a, (text s.rip).Contains a ∨ (childText s.rip).Contains a ∨
      (rngThunk s.rip).Contains a → g.executable a ∧ canonical a = true
  readGrant : ∀ a, (frame s.regs.rsp).Contains a ∨ (childFrame s.regs.rsp).Contains a ∨
      (returnSlot s.regs.rsp).Contains a ∨ (clockSlot s.rip).Contains a ∨ (rngSlot s.rip).Contains a →
      g.readable a ∧ canonical a = true
  writeGrant : ∀ a, (frame s.regs.rsp).Contains a ∨ (childFrame s.regs.rsp).Contains a ∨ (tick s).Contains a →
      g.writable a ∧ canonical a = true
  clockExecutable : canonical clockAPI = true ∧ g.executable clockAPI
  rngExecutable : canonical rngAPI = true ∧ g.executable rngAPI
  apiDistinct : clockAPI ≠ rngAPI
  apiOutside : ∀ api ∈ [clockAPI, rngAPI], ∀ r ∈ [text s.rip, childText s.rip, rngThunk s.rip],
    ¬ r.Contains api
  resumeSP : canonical (s.regs.rsp + 8) = true
  resume : canonical (continuation s) = true ∧ g.executable (continuation s)
  returnOutside : ∀ r ∈ [text s.rip, childText s.rip, rngThunk s.rip], ¬ r.Contains (continuation s)
  returnNotAPI : continuation s ≠ clockAPI ∧ continuation s ≠ rngAPI
  childReturnNotAPI : s.rip + 27#64 ≠ clockAPI

structure RandomEvent where
  destination : Val
  length : Val
  entropyWrites : List Val
  deriving DecidableEq

structure Observation where
  pc : Val
  width : Nat
  read : Option (Val × Nat)
  write : Option (Val × Nat)
  random : Option RandomEvent
  deriving DecidableEq

def observe (s : Cpu) (i : Instr) : Observation :=
  match i.op with
  | .push _ _ | .call _ => ⟨s.rip, i.len, none, some (s.regs.rsp - 8, 8), none⟩
  | .pop _ _ | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none, none⟩
  | .jmp (.indirect _) => ⟨s.rip, i.len, some (s.rip + 6 + 34273, 8), none, none⟩
  | .mov .q (.mem _) _ => ⟨s.rip, i.len, none, some (s.regs.rbx, 8), none⟩
  | _ => ⟨s.rip, i.len, none, none, none⟩

def randomEvent (c : RandomCompletion) (s : Cpu) : Observation :=
  ⟨s.rip, 0, none, none, some ⟨s.regs.rdi, s.regs.rsi,
    c.bytes.zipIdx.map (fun (_, i) => s.regs.rdi + BitVec.ofNat 64 i)⟩⟩

def width (i : Slot) : Nat := widths[i.val]!
def pcAt (base : Val) (i : Slot) : Val := base + BitVec.ofNat 64 offsets[i.val]!

inductive Replay (random : RandomCompletion) (api base stop dest : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay random api base stop dest s [] s
  | ordinary {s t u : Cpu} {trace : List Observation} (i : Slot) (insn : Instr)
      (live : s.ms = none) (running : s.rip ≠ stop) (outside : s.rip ≠ api)
      (pc : s.rip = pcAt base i) (bytes : fetched s (width i) = bytesAt i)
      (decoded : decode (fetched s (width i)) = some insn) (retired : step insn s = t)
      (tail : Replay random api base stop dest t trace u) :
      Replay random api base stop dest s (observe s insn :: trace) u
  | loader {s t u : Cpu} {trace : List Observation}
      (live : s.ms = none) (running : s.rip ≠ stop) (outside : s.rip ≠ api)
      (pc : s.rip = (rngThunk base).base) (bytes : fetched s importImage.length = importImage)
      (retired : step importInstruction s = t) (tail : Replay random api base stop dest t trace u) :
      Replay random api base stop dest s (observe s importInstruction :: trace) u
  | system {s u : Cpu} {trace : List Observation}
      (live : s.ms = none) (running : s.rip ≠ stop) (atAPI : s.rip = api)
      (permitted : CallPermitted s dest) (tail : Replay random api base stop dest (random.finish s) trace u) :
      Replay random api base stop dest s (randomEvent random s :: trace) u

structure Transcript where
  before : List Observation
  clock : List Discv5.ShellNow.X86_64.MacOS.Observation
  after : List Observation

def Transcript.length (trace : Transcript) : Nat := trace.before.length + trace.clock.length + trace.after.length

inductive Completed (s : Cpu) (clockAPI rngAPI : Val) (clock : Discv5.ShellNow.X86_64.MacOS.Completion)
    (random : RandomCompletion) : Cpu → Transcript → Prop where
  | returned {a b t : Cpu} {before after : List Observation}
      {events : List Discv5.ShellNow.X86_64.MacOS.Observation} :
      Replay random rngAPI s.rip (childBase s.rip) (output s) s before a → a.rip = childBase s.rip →
      Discv5.ShellNow.X86_64.MacOS.Finished clockAPI clock a b events →
      Replay random rngAPI s.rip (continuation s) (output s) b after t → t.rip = continuation s →
      Completed s clockAPI rngAPI clock random t ⟨before, events, after⟩

end Discv5.ShellClock.X86_64.Macos
