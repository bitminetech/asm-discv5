import Models.Discv5ShellOpenX86_64MacOSReplay

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

def mainImage := body .pinned

def text (base : Val) : Region := ⟨base, mainImage.length⟩

def sockaddrText (base : Val) : Region :=
  ⟨sockaddrBase base, (Discv5.ShellSockaddr.X86_64.Profile.macos.image).length⟩

def endpointText (base : Val) : Region :=
  ⟨endpointBase base, (Discv5.ShellEndpoint.X86_64.image .macos).length⟩

/-- The frame includes six saved words, 152 local bytes and the return word
pushed by each of the two non-overlapping System V calls. -/
def frame (sp : Val) : Region := ⟨sp - 208, 208⟩
def returnSlot (sp : Val) : Region := ⟨sp, 8⟩
def context (s : Cpu) : Region := ⟨s.regs.rsi, 64⟩
def input (s : Cpu) : Region := ⟨s.regs.rdi, 32⟩
def eventRegion (s : Cpu) : Region := ⟨s.regs.rdx, 56⟩

def auxiliary (sp : Val) : Region := ⟨sp - 224, 16⟩
def tlsRegion : Region := ⟨host.tls, 4⟩
def slotRegion (base : Val) (op : Operation) : Region := ⟨pointer base op, 8⟩
def binderRegion (base : Val) : Region := ⟨resolverSlot base, 8⟩
def stubText (base : Val) (op : Operation) : Region := ⟨stub base op, 6⟩
def helperText (base : Val) (op : Operation) : Region := ⟨helper base op, 10⟩
def resolverText (base : Val) : Region := ⟨resolverCode base, 15⟩

def loaderText (base : Val) : List Region :=
  [resolverText base] ++ imports.map (stubText base) ++ imports.map (helperText base)

def systemWrites (s : Cpu) : List Region :=
  [tlsRegion, auxiliary s.regs.rsp] ++ imports.map (slotRegion s.rip)

def SystemWrite (s : Cpu) (a : Val) : Prop :=
  ∃ r ∈ systemWrites s, r.Contains a

def Code (s : Cpu) (a : Val) : Prop :=
  (text s.rip).Contains a ∨ (sockaddrText s.rip).Contains a ∨ (endpointText s.rip).Contains a ∨
    ∃ r ∈ loaderText s.rip, r.Contains a

def Reads (s : Cpu) (a : Val) : Prop :=
  (frame s.regs.rsp).Contains a ∨ (returnSlot s.regs.rsp).Contains a ∨
    (context s).Contains a ∨ (input s).Contains a ∨ (binderRegion s.rip).Contains a ∨ SystemWrite s a

def Writes (s : Cpu) (a : Val) : Prop :=
  (frame s.regs.rsp).Contains a ∨ (context s).Contains a ∨ (eventRegion s).Contains a ∨ SystemWrite s a

def Frame (s t : Cpu) : Prop :=
  ∀ a, ¬ Writes s a → t.mem.read a = s.mem.read a

def Loaded (m : Mem) (base : Val) (bytes : List UInt8) : Prop :=
  ∀ i < bytes.length, m.read (base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec

structure Entry (g : Grants) (ep : UDPEndpoint) (s : Cpu) : Prop where
  loaded : Loaded s.mem s.rip mainImage
  sockaddrLoaded : Loaded s.mem (sockaddrBase s.rip) Discv5.ShellSockaddr.X86_64.Profile.macos.image
  endpointLoaded : Loaded s.mem (endpointBase s.rip) (Discv5.ShellEndpoint.X86_64.image .macos)
  stubLoaded : ∀ op, Loaded s.mem (stub s.rip op) (route .pinned op).stubCode
  helperLoaded : ∀ op, Loaded s.mem (helper s.rip op) (route .pinned op).helperCode
  commonLoaded : Loaded s.mem (resolverCode s.rip) (commonCode .pinned)
  slots : ∀ op, s.mem.readSize .q (pointer s.rip op) = initialTarget s.rip op
  binderTarget : s.mem.readSize .q (resolverSlot s.rip) = host.resolver
  loaderValid : ∀ r ∈ loaderText s.rip ++ [binderRegion s.rip] ++ systemWrites s, r.Valid
  binderApart : ∀ a, (binderRegion s.rip).Contains a → ¬ Writes s a
  systemApart : ∀ r ∈ systemWrites s, ∀ w ∈ [frame s.regs.rsp, context s, eventRegion s], r.Disjoint w
  slotApart : ∀ op, (slotRegion s.rip op).Disjoint (auxiliary s.regs.rsp) ∧
    (slotRegion s.rip op).Disjoint tlsRegion ∧
    ∀ other, op ≠ other → (slotRegion s.rip op).Disjoint (slotRegion s.rip other)
  tlsApart : tlsRegion.Disjoint (auxiliary s.regs.rsp)
  tlsAligned : host.tls.toNat % 4 = 0
  tlsLive : host.tls ≠ 0
  slotAligned : ∀ op, (pointer s.rip op).toNat % 8 = 0
  targets : ∀ a, (a = host.resolver ∨ ∃ op, a = host.exportPC op) →
    canonical a = true ∧ g.executable a ∧ a ≠ continuation s ∧ ¬ Code s a ∧ ¬ Writes s a
  distinct : ∀ op other, host.exportPC op = host.exportPC other → op = other
  separate : ∀ op, host.exportPC op ≠ host.resolver
  loaderRoom : 224 ≤ s.regs.rsp.toNat
  live : s.ms = none
  codeRoom : 384 ≤ s.rip.toNat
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

end Discv5.ShellOpen.X86_64.MacOS
