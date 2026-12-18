import Models.Discv5ShellOpenX86_64WindowsReplay

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

def text (base : Val) : Region := ⟨base, body.length⟩

def sockaddrText (base : Val) : Region :=
  ⟨sockaddrBase base, (Discv5.ShellSockaddr.X86_64.Profile.windows.image).length⟩

def endpointText (base : Val) : Region :=
  ⟨endpointBase base, (Discv5.ShellEndpoint.X86_64.image .windows).length⟩

/-- The frame includes six saved words, 600 local bytes including home space,
and one nested return word shared by the helper and native calls. -/
def frame (sp : Val) : Region := ⟨sp - 656, 656⟩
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

def stubText (base : Val) (op : Operation) : Region := ⟨stub op base, 6⟩
def iat (base : Val) (op : Operation) : Region := ⟨iatSlot base op, 8⟩

structure Entry (g : Grants) (ep : UDPEndpoint) (s : Cpu) : Prop where
  loaded : Loaded s.mem s.rip body
  sockaddrLoaded : Loaded s.mem (sockaddrBase s.rip) Discv5.ShellSockaddr.X86_64.Profile.windows.image
  endpointLoaded : Loaded s.mem (endpointBase s.rip) (Discv5.ShellEndpoint.X86_64.image .windows)
  thunks : ∀ op, Loaded s.mem (stub op s.rip) (stubBytes op)
  stubValid : ∀ op, (stubText s.rip op).Valid
  iatValid : ∀ op, (iat s.rip op).Valid
  stubGrant : ∀ op a, (stubText s.rip op).Contains a → g.executable a ∧ canonical a = true ∧ ¬ Writes s a
  slotGrant : ∀ op a, (iat s.rip op).Contains a → g.readable a ∧ canonical a = true ∧ ¬ Writes s a
  stubLive : ∀ op, stub op s.rip ≠ continuation s
  targets : ∀ op, canonical (api s op) = true ∧ g.executable (api s op) ∧
    ¬ Code s (api s op) ∧ api s op ≠ continuation s ∧ ¬ Writes s (api s op) ∧
    ∀ other, api s op ≠ stub other s.rip
  distinct : ∀ op other, api s op = api s other → op = other
  live : s.ms = none
  codeRoom : 416 ≤ s.rip.toNat
  codeValid : (text s.rip).Valid
  sockaddrCodeValid : (sockaddrText s.rip).Valid
  endpointCodeValid : (endpointText s.rip).Valid
  stackRoom : 656 ≤ s.regs.rsp.toNat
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

end Discv5.ShellOpen.X86_64.Windows
