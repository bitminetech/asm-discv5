import Models.Discv5ShellSendX86_64WindowsReplay
import Models.Discv5ShellSendX86_64Linux

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSend.X86_64.Linux (returnSlot context actionRegion eventRegion
  encodeAction encodeSocket encodeEvent)

def wrapperCode (base : Val) : Region := ⟨base, wrapperImage.length⟩

def childCode (base : Val) : Region :=
  ⟨childPC base, Discv5.ShellSockaddr.X86_64.Profile.windowsImage.length⟩


def importSlot (base : Val) (name : Import) : Region := ⟨slotPC base name, 8⟩

def frame (sp : Val) : Region := ⟨sp - 240, 240⟩
def localSP (s : Cpu) : Val := s.regs.rsp - 232
def sockaddrAddress (s : Cpu) : Val := localSP s + 48

def thunkCode (base : Val) (name : Import) : Region := ⟨thunkPC base name, 6⟩

def textRegions (base : Val) : List Region :=
  [wrapperCode base, childCode base, thunkCode base .sendto, thunkCode base .lastError]

def inputRegions (s : Cpu) (action : Action) : List Region :=
  [returnSlot s.regs.rsp, context s, actionRegion s action,
    importSlot s.rip .sendto, importSlot s.rip .lastError]

def writableRegions (_api : APIs) (s : Cpu) : List Region :=
  [frame s.regs.rsp, eventRegion s]

def mayWrite (_api : APIs) (s : Cpu) (a : Val) : Prop :=
  (frame s.regs.rsp).Contains a ∨ (eventRegion s).Contains a

def Frame (api : APIs) (s t : Cpu) : Prop :=
  ∀ a, ¬mayWrite api s a → t.mem.read a = s.mem.read a

def loadedAt (m : Mem) (base : Val) (image : List UInt8) : Prop :=
  ∀ i < image.length, m.read (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

/-- The executable's two two IAT slots must bind the declared Winsock operations. -/
structure ScopedEntry (api : APIs) (g : Grants) (table : DescriptorTable) (socket : Socket)
    (action : Action) (s : Cpu) : Prop where
  wrapperLoaded : loadedAt s.mem s.rip wrapperImage
  childLoaded : loadedAt s.mem (childPC s.rip) Discv5.ShellSockaddr.X86_64.Profile.windowsImage
  thunkLoaded : ∀ name, loadedAt s.mem (thunkPC s.rip name) (thunkImage name)
  sendSlot : s.mem.readSize .q (slotPC s.rip .sendto) = api.sendto
  errorSlot : s.mem.readSize .q (slotPC s.rip .lastError) = api.lastError
  live : s.ms = none
  stackRoom : 240 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  contextAligned : s.regs.rdi.toNat % 8 = 0
  actionAligned : s.regs.rsi.toNat % 8 = 0
  eventAligned : s.regs.rdx.toNat % 8 = 0
  codePairwise : (textRegions s.rip).Pairwise Region.Disjoint
  textValid : ∀ r ∈ textRegions s.rip, Region.Valid r
  dataValid : ∀ r ∈ inputRegions s action ++ writableRegions api s, Region.Valid r
  writesPairwise : [frame s.regs.rsp, eventRegion s].Pairwise Region.Disjoint
  writesSeparate : ∀ w ∈ writableRegions api s, ∀ r ∈ textRegions s.rip ++ inputRegions s action,
    w.Disjoint r
  codeGrant : ∀ r ∈ textRegions s.rip, ∀ a, r.Contains a → g.executable a ∧ canonical a = true
  readGrant : ∀ r ∈ inputRegions s action ++ [frame s.regs.rsp],
    ∀ a, r.Contains a → g.readable a ∧ canonical a = true
  writeGrant : ∀ a, mayWrite api s a → g.writable a ∧ canonical a = true
  outsideReturns : ∀ next ∈ [continuation s, api.sendto, api.lastError],
    canonical next = true ∧ g.executable next ∧ ∀ r ∈ textRegions s.rip, ¬r.Contains next
  distinctReturns : [continuation s, api.sendto, api.lastError].Nodup
  returnSP : canonical (s.regs.rsp + 8) = true
  owns : Owns table socket
  checkedAction : action.WellFormed
  socketEncoded : encodeSocket s socket
  actionEncoded : encodeAction s action

end Discv5.ShellSend.X86_64.Windows
