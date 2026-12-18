import Models.Discv5ShellOpenX86_64LinuxReplay

namespace Discv5.ShellOpen.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Linux

def text (base : Val) : Region := ⟨base, image.length⟩

def sockaddrText (base : Val) : Region :=
  ⟨sockaddrBase base, (Discv5.ShellSockaddr.X86_64.Profile.linux.image).length⟩

def endpointText (base : Val) : Region :=
  ⟨endpointBase base, (Discv5.ShellEndpoint.X86_64.image .linux).length⟩

/-- The frame includes six saved words, 152 local bytes and the return word
pushed by each of the two non-overlapping System V calls. -/
def frame (sp : Val) : Region := ⟨sp - 208, 208⟩
def returnSlot (sp : Val) : Region := ⟨sp, 8⟩
def context (s : Cpu) : Region := ⟨s.regs.rsi, 64⟩
def input (s : Cpu) : Region := ⟨s.regs.rdi, 32⟩
def eventRegion (s : Cpu) : Region := ⟨s.regs.rdx, 56⟩

def Code (s : Cpu) (a : Val) : Prop :=
  (text s.rip).Contains a ∨ (sockaddrText s.rip).Contains a ∨ (endpointText s.rip).Contains a

def Reads (s : Cpu) (a : Val) : Prop :=
  (frame s.regs.rsp).Contains a ∨ (returnSlot s.regs.rsp).Contains a ∨
    (context s).Contains a ∨ (input s).Contains a

def Writes (s : Cpu) (a : Val) : Prop :=
  (frame s.regs.rsp).Contains a ∨ (context s).Contains a ∨ (eventRegion s).Contains a

def Frame (s t : Cpu) : Prop :=
  ∀ a, ¬ Writes s a → t.mem.read a = s.mem.read a

def Loaded (m : Mem) (base : Val) (bytes : List UInt8) : Prop :=
  ∀ i < bytes.length, m.read (base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec

structure Entry (g : Grants) (ep : UDPEndpoint) (s : Cpu) : Prop where
  loaded : Loaded s.mem s.rip image
  sockaddrLoaded : Loaded s.mem (sockaddrBase s.rip) Discv5.ShellSockaddr.X86_64.Profile.linux.image
  endpointLoaded : Loaded s.mem (endpointBase s.rip) (Discv5.ShellEndpoint.X86_64.image .linux)
  live : s.ms = none
  codeRoom : 416 ≤ s.rip.toNat
  codeValid : (text s.rip).Valid
  sockaddrCodeValid : (sockaddrText s.rip).Valid
  endpointCodeValid : (endpointText s.rip).Valid
  stackRoom : 208 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  inputAligned : s.regs.rdi.toNat % 8 = 0
  contextAligned : s.regs.rsi.toNat % 8 = 0
  eventAligned : s.regs.rdx.toNat % 8 = 0
  regionsValid : ∀ r ∈ [frame s.regs.rsp, returnSlot s.regs.rsp, context s,
    input s, eventRegion s], r.Valid
  codeApart : ∀ a, Code s a → ¬ Writes s a
  inputApart : ∀ r ∈ [returnSlot s.regs.rsp, input s], ∀ a,
    r.Contains a → ¬ Writes s a
  frameApart : (frame s.regs.rsp).Disjoint (context s)
  eventApart : (context s).Disjoint (eventRegion s)
  outputApart : (frame s.regs.rsp).Disjoint (eventRegion s)
  codeGrant : ∀ a, Code s a → g.executable a ∧ canonical a = true
  readGrant : ∀ a, Reads s a → g.readable a ∧ canonical a = true
  writeGrant : ∀ a, Writes s a → g.writable a ∧ canonical a = true
  resumeSP : canonical (s.regs.rsp + 8) = true
  resume : canonical (continuation s) = true ∧ g.executable (continuation s)
  returnOutside : ¬ Code s (continuation s)
  encoded : Discv5.ShellSockaddr.X86_64.Encoded s ep
  direction : s.flags.df = false

end Discv5.ShellOpen.X86_64.Linux
