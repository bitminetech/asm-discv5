import Models.Discv5ShellReceiveX86_64WindowsReplay

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants)

def linkedCode (s : Cpu) : List Region :=
  codeRegions s.rip ++
  [Discv5.ShellNow.X86_64.Windows.text (clockPC s.rip),
   Discv5.ShellNow.X86_64.Windows.importCode (clockPC s.rip),
   ⟨endpointPC s.rip, (Discv5.ShellEndpoint.X86_64.image .windows).length⟩]

def stableData (s : Cpu) : List Region :=
  [returnWord s, context s, deadlineWord s,
   Discv5.ShellNow.X86_64.Windows.importSlot (clockPC s.rip)] ++ iatRegions s.rip

def Loaded (m : Mem) (address : Val) (bytes : List UInt8) : Prop :=
  ∀ n < bytes.length, m.read (address + BitVec.ofNat 64 n) = bytes[n]!.toBitVec

/-- The loader keeps the genuine named API bindings stable. The context
retains its live nonblocking UDP socket through the call. -/
structure Entry (g : Grants) (api : APIs) (table : DescriptorTable) (socket : Socket)
    (deadline : UInt64) (s : Cpu) : Prop where
  running : s.ms = none
  wrapper : Loaded s.mem s.rip body
  pollThunkLoaded : Loaded s.mem (pollPC s.rip) pollThunk
  receiveThunkLoaded : Loaded s.mem (receivePC s.rip) receiveThunk
  errorThunkLoaded : Loaded s.mem (errorPC s.rip) errorThunk
  clockLoaded : Loaded s.mem (clockPC s.rip) Discv5.ShellNow.X86_64.Windows.image
  clockThunkLoaded : Loaded s.mem
    (Discv5.ShellNow.X86_64.Windows.importCode (clockPC s.rip)).base
    Discv5.ShellNow.X86_64.Windows.importImage
  endpointLoaded : Discv5.ShellEndpoint.X86_64.ImageLoaded .windows (endpointPC s.rip) s.mem
  clockIAT : s.mem.readSize .q (Discv5.ShellNow.X86_64.Windows.importSlot (clockPC s.rip)).base = api.clock
  pollIAT : s.mem.readSize .q (pollPC s.rip + 6 + 0x136a) = api.poll
  receiveIAT : s.mem.readSize .q (receivePC s.rip + 6 + 0x138a) = api.receive
  errorIAT : s.mem.readSize .q (errorPC s.rip + 6 + 0x13a2) = api.error
  codeRoom : 0x3c0 ≤ s.rip.toNat
  stackRoom : 304 ≤ s.regs.rsp.toNat
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  eventAlignment : s.regs.rdx.toNat % 8 = 0
  eventEnd : s.regs.rdx.toNat + eventCapacity < 2^64
  apiDistinct : [api.clock, api.poll, api.receive, api.error].Nodup
  apiCode : ∀ a ∈ [api.clock, api.poll, api.receive, api.error, resume s],
    canonical a = true ∧ g.executable a
  apiApart : ∀ a ∈ [api.clock, api.poll, api.receive, api.error],
    a ≠ resume s ∧ ∀ region ∈ linkedCode s ++ stableData s, ¬region.Contains a
  resumeOutside : ∀ region ∈ linkedCode s, ¬region.Contains (resume s)
  executableStable : ∀ a ∈ [api.clock, api.poll, api.receive, api.error, resume s],
    ∀ region ∈ ownerWrites s, ¬region.Contains a
  regionsValid : ∀ region ∈ linkedCode s ++ stableData s ++ ownerWrites s, region.Valid
  execute : ∀ region ∈ linkedCode s, ∀ a, region.Contains a → g.executable a ∧ canonical a = true
  reads : ∀ region ∈ stack s :: stableData s, ∀ a, region.Contains a → g.readable a ∧ canonical a = true
  writes : ∀ region ∈ ownerWrites s, ∀ a, region.Contains a → g.writable a ∧ canonical a = true
  immutable : ∀ region ∈ linkedCode s ++ stableData s,
    ∀ output ∈ ownerWrites s, region.Disjoint output
  separate : (stack s).Disjoint (event s)
  owns : Owns table socket
  descriptor : s.mem.readSize .q s.regs.rdi = socket.descriptor.toBitVec
  deadline : s.mem.readSize .q s.regs.rsi = deadline.toBitVec
  direction : s.flags.df = false
  resumeSP : canonical (s.regs.rsp + 8) = true

end Discv5.ShellReceive.X86_64.Windows
