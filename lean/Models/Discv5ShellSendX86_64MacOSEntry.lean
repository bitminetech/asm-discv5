import Models.Discv5ShellSendX86_64MacOSReplay
import Models.Discv5ShellSendX86_64Linux

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSend.X86_64.Linux (frame returnSlot context actionRegion eventRegion
  encodeAction encodeSocket encodeEvent sockaddrAddress)

def wrapperCode (base : Val) : Region := ⟨base, wrapperImage.length⟩

def childCode (base : Val) : Region :=
  ⟨childPC base, Discv5.ShellSockaddr.X86_64.Profile.macosImage.length⟩


def importSlot (base : Val) (name : Import) : Region := ⟨slotPC base name, 8⟩

def errnoStorage (api : APIs) : Region := ⟨api.threadErrno, 4⟩

def legacyErrnoStorage (api : APIs) : Region := ⟨api.legacyErrno, 4⟩

def textRegions (base : Val) : List Region :=
  [wrapperCode base, childCode base]

def inputRegions (s : Cpu) (action : Action) : List Region :=
  [returnSlot s.regs.rsp, context s, actionRegion s action,
    importSlot s.rip .sendto, importSlot s.rip .errno]

def writableRegions (api : APIs) (s : Cpu) : List Region :=
  [frame s.regs.rsp, eventRegion s, errnoStorage api, legacyErrnoStorage api]

def mayWrite (api : APIs) (s : Cpu) (a : Val) : Prop :=
  (frame s.regs.rsp).Contains a ∨ (eventRegion s).Contains a ∨ (errnoStorage api).Contains a ∨ (legacyErrnoStorage api).Contains a

def Frame (api : APIs) (s t : Cpu) : Prop :=
  ∀ a, ¬mayWrite api s a → t.mem.read a = s.mem.read a

def loadedAt (m : Mem) (base : Val) (image : List UInt8) : Prop :=
  ∀ i < image.length, m.read (base + BitVec.ofNat 64 i) = image[i]!.toBitVec

/-- The executable's two non-lazy GOT slots already name the imported libSystem entries. -/
structure ScopedEntry (api : APIs) (g : Grants) (table : DescriptorTable) (socket : Socket)
    (action : Action) (s : Cpu) : Prop where
  wrapperLoaded : loadedAt s.mem s.rip wrapperImage
  childLoaded : loadedAt s.mem (childPC s.rip) Discv5.ShellSockaddr.X86_64.Profile.macosImage
  sendSlot : s.mem.readSize .q (slotPC s.rip .sendto) = api.sendto
  errnoSlot : s.mem.readSize .q (slotPC s.rip .errno) = api.errno
  live : s.ms = none
  stackRoom : 192 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  contextAligned : s.regs.rdi.toNat % 8 = 0
  actionAligned : s.regs.rsi.toNat % 8 = 0
  eventAligned : s.regs.rdx.toNat % 8 = 0
  codePairwise : (textRegions s.rip).Pairwise Region.Disjoint
  textValid : ∀ r ∈ textRegions s.rip, Region.Valid r
  dataValid : ∀ r ∈ inputRegions s action ++ writableRegions api s, Region.Valid r
  writesPairwise : [frame s.regs.rsp, eventRegion s, errnoStorage api].Pairwise Region.Disjoint
  legacyErrnoApart : ∀ r ∈ [frame s.regs.rsp, eventRegion s], r.Disjoint (legacyErrnoStorage api)
  writesSeparate : ∀ w ∈ writableRegions api s, ∀ r ∈ textRegions s.rip ++ inputRegions s action,
    w.Disjoint r
  codeGrant : ∀ r ∈ textRegions s.rip, ∀ a, r.Contains a → g.executable a ∧ canonical a = true
  readGrant : ∀ r ∈ inputRegions s action ++ [frame s.regs.rsp, errnoStorage api],
    ∀ a, r.Contains a → g.readable a ∧ canonical a = true
  writeGrant : ∀ a, mayWrite api s a → g.writable a ∧ canonical a = true
  outsideReturns : ∀ next ∈ [continuation s, api.sendto, api.errno],
    canonical next = true ∧ g.executable next ∧ ∀ r ∈ textRegions s.rip, ¬r.Contains next
  distinctReturns : [continuation s, api.sendto, api.errno].Nodup
  returnSP : canonical (s.regs.rsp + 8) = true
  owns : Owns table socket
  descriptorWidth : socket.descriptor.toNat < 2^31
  checkedAction : action.WellFormed
  socketEncoded : encodeSocket s socket
  actionEncoded : encodeAction s action

end Discv5.ShellSend.X86_64.MacOS
