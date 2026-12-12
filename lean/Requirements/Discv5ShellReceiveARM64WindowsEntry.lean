import Models.Discv5ShellReceiveARM64WindowsReplay

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded)

def clockState (s : State) : State := {s with pc := clockPC s.pc}

def linkedCode (s : State) : List Region :=
  codeRegions s.pc ++
  [Discv5.ShellNow.ARM64.System.mainRegion .windows (clockState s),
   Discv5.ShellNow.ARM64.System.importRegion .windows (clockState s),
   ⟨endpointPC s.pc, (Discv5.ShellEndpoint.ARM64.image .windows).length⟩]

def stableData (s : State) : List Region :=
  [context s, deadlineWord s, Discv5.ShellNow.ARM64.System.slotRegion .windows (clockState s)] ++
    iatRegions s.pc

/-- The loader keeps the genuine named API bindings stable under a common
page-compatible slide. The context retains its live nonblocking UDP socket
throughout the call, including any period blocked inside WSAPoll. -/
structure Entry (api : APIs) (table : DescriptorTable) (socket : Socket)
    (deadline : UInt64) (s : State) : Prop where
  running : s.status = .Running
  wrapper : Loaded words s.pc s.mem
  pollThunkLoaded : Loaded pollThunk (pollPC s.pc) s.mem
  receiveThunkLoaded : Loaded receiveThunk (receivePC s.pc) s.mem
  errorThunkLoaded : Loaded errorThunk (errorPC s.pc) s.mem
  clockLoaded : Loaded (Discv5.ShellNow.ARM64.System.words .windows) (clockPC s.pc) s.mem
  clockThunkLoaded : Loaded (Discv5.ShellNow.ARM64.System.importWords .windows)
    (Discv5.ShellNow.ARM64.System.importPC .windows (clockPC s.pc)) s.mem
  endpointLoaded : Discv5.ShellEndpoint.ARM64.ImageLoaded .windows (endpointPC s.pc) s.mem
  clockIAT : s.mem.read64 (Discv5.ShellNow.ARM64.System.slot .windows (clockPC s.pc)) = api.clock
  pollIAT : s.mem.read64 (iatSlot (pollPC s.pc) 0xb80) = api.poll
  receiveIAT : s.mem.read64 (iatSlot (receivePC s.pc) 0xbb0) = api.receive
  errorIAT : s.mem.read64 (iatSlot (errorPC s.pc) 0xb78) = api.error
  codeRoom : 0x3c0 ≤ s.pc.toNat
  stackRoom : 304 ≤ s.sp.toNat
  stackAlignment : s.sp.toNat % 16 = 0
  eventAlignment : (event s).base.toNat % 8 = 0
  eventEnd : (event s).base.toNat + eventCapacity < 2^64
  apiDistinct : [api.clock, api.poll, api.receive, api.error].Nodup
  apiCode : ∀ a ∈ [api.clock, api.poll, api.receive, api.error, resume s],
    a.toNat % 4 = 0 ∧ s.mem.canExec a 4 = true
  apiApart : ∀ a ∈ [api.clock, api.poll, api.receive, api.error],
    a ≠ resume s ∧ ∀ region ∈ linkedCode s ++ stableData s, ¬region.Contains a
  resumeOutside : ∀ region ∈ linkedCode s, ¬region.Contains (resume s)
  executableStable : ∀ a ∈ [api.clock, api.poll, api.receive, api.error, resume s],
    ∀ region ∈ ownerWrites s, ∀ i < 4, ¬region.Contains (a + BitVec.ofNat 64 i)
  regionsValid : ∀ region ∈ linkedCode s ++ stableData s ++ ownerWrites s, region.Valid
  reads : ∀ region ∈ stack s :: stableData s, s.mem.canRead region.base region.size = true
  writes : ∀ region ∈ ownerWrites s, s.mem.canWrite region.base region.size = true
  immutable : ∀ region ∈ linkedCode s ++ stableData s,
    ∀ output ∈ ownerWrites s, region.Disjoint output
  separate : (stack s).Disjoint (event s)
  owns : Owns table socket
  descriptor : s.mem.read64 (s.readReg64 .x0) = socket.descriptor.toBitVec
  deadline : s.mem.read64 (s.readReg64 .x1) = deadline.toBitVec

end Discv5.ShellReceive.ARM64.Windows
