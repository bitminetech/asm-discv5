import Models.Discv5ShellReceiveX86_64LinuxReplay
import Requirements.Discv5ShellNowX86_64Linux
import Reference.Discv5ShellReceiveLinuxWait

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)

def text (base : Val) : Region := ⟨base, image.length⟩

def clockText (base : Val) : Region :=
  ⟨clockBase base, Discv5.ShellNow.X86_64.Linux.image.length⟩

def endpointText (base : Val) : Region :=
  ⟨endpointBase base, (Discv5.ShellEndpoint.X86_64.image .linux).length⟩

/-- Parent frame below the incoming return word, including the real outbound
return word and the twenty-four bytes used by the Linux clock child. -/
def frame (sp : Val) : Region := ⟨sp - 248, 248⟩
def returnSlot (sp : Val) : Region := ⟨sp, 8⟩
def context (s : Cpu) : Region := ⟨s.regs.rdi, 64⟩
def deadlineRegion (s : Cpu) : Region := ⟨s.regs.rsi, 8⟩
def eventRegion (s : Cpu) : Region := ⟨s.regs.rdx, eventCapacity⟩

def Code (s : Cpu) (a : Val) : Prop :=
  (text s.rip).Contains a ∨ (clockText s.rip).Contains a ∨ (endpointText s.rip).Contains a

def Reads (s : Cpu) (a : Val) : Prop :=
  (frame s.regs.rsp).Contains a ∨ (returnSlot s.regs.rsp).Contains a ∨
    (context s).Contains a ∨ (deadlineRegion s).Contains a

def Writes (s : Cpu) (a : Val) : Prop :=
  (frame s.regs.rsp).Contains a ∨ (eventRegion s).Contains a

def Frame (s t : Cpu) : Prop :=
  ∀ a, ¬ Writes s a → t.mem.read a = s.mem.read a

def Loaded (m : Mem) (base : Val) (bytes : List UInt8) : Prop :=
  ∀ i < bytes.length, m.read (base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec

/-- The deadline is an input word at the second argument address and remains
stable. Ownership is exclusive for the live socket throughout the native wait
or receive; unrelated descriptors need not remain stable. -/
structure Entry (g : Grants) (table : DescriptorTable) (socket : Socket)
    (deadline : UInt64) (s : Cpu) : Prop where
  loaded : Loaded s.mem s.rip image
  clockLoaded : Loaded s.mem (clockBase s.rip) Discv5.ShellNow.X86_64.Linux.image
  endpointLoaded : Loaded s.mem (endpointBase s.rip) (Discv5.ShellEndpoint.X86_64.image .linux)
  live : s.ms = none
  codeRoom : 800 ≤ s.rip.toNat
  codeValid : (text s.rip).Valid
  clockCodeValid : (clockText s.rip).Valid
  endpointCodeValid : (endpointText s.rip).Valid
  stackRoom : 248 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  eventAligned : s.regs.rdx.toNat % 8 = 0
  regionsValid : ∀ r ∈ [frame s.regs.rsp, returnSlot s.regs.rsp, context s,
    deadlineRegion s, eventRegion s], r.Valid
  codeApart : ∀ a, Code s a → ¬ Writes s a
  inputApart : ∀ r ∈ [returnSlot s.regs.rsp, context s, deadlineRegion s], ∀ a,
    r.Contains a → ¬ Writes s a
  outputApart : (frame s.regs.rsp).Disjoint (eventRegion s)
  codeGrant : ∀ a, Code s a → g.executable a ∧ canonical a = true
  readGrant : ∀ a, Reads s a → g.readable a ∧ canonical a = true
  writeGrant : ∀ a, Writes s a → g.writable a ∧ canonical a = true
  resumeSP : canonical (s.regs.rsp + 8) = true
  resume : canonical (continuation s) = true ∧ g.executable (continuation s)
  returnOutside : ¬ Code s (continuation s)
  owns : Owns table socket
  descriptorCompatible : socket.descriptor.toNat < 2 ^ 31
  socketEncoding : s.mem.readSize .q s.regs.rdi = socket.descriptor.toBitVec
  deadlineEncoding : s.mem.readSize .q s.regs.rsi = deadline.toBitVec
  direction : s.flags.df = false

end Discv5.ShellReceive.X86_64.Linux
