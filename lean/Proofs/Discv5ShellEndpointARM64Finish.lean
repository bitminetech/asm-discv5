import Proofs.Discv5ShellEndpointARM64Mapped

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation observe)

set_option maxRecDepth 6400
set_option maxHeartbeats 2400000

def tail4 (s : State) : List Observation :=
  [writing s 21 16 4, plain s 22, writing s 23 8 8, plain s 24, plain s 25]

def tail6 (s : State) : List Observation :=
  [reading s 26 8 16, writing s 27 16 16, plain s 28, writing s 29 8 8, plain s 30, plain s 31]

def tail0 (s : State) : List Observation := [plain s 32, plain s 33]

def mem4 (m : Memory) (dest value : Address) : Memory :=
  (m.write32 (dest + 16#64) (value.truncate 32)).write64 (dest + 8#64) 4

def mem6 (m : Memory) (dest low high : Address) : Memory :=
  ((m.write64 (dest + 16#64) low).write64 (dest + 24#64) high).write64 (dest + 8#64) 6

def wrote4 (s u : State) : State :=
  memoryAt u (u.mem.write32 (output s + 16#64) ((u.readReg64 (.gpr 11)).truncate 32)) (sitePC s.pc 22)

def tagged4 (s u : State) : State := writeAt (wrote4 s u) 9 4 (sitePC s.pc 23)

def marked4 (s u : State) : State :=
  memoryAt (tagged4 s u) (mem4 u.mem (output s) (u.readReg64 (.gpr 11))) (sitePC s.pc 24)

def returned4 (s u : State) : State :=
  (writeAt (marked4 s u) 0 1 (sitePC s.pc 25)).setPC (continuation s)

theorem finish4 {profile : Profile} {s u : State} (entry : Entry profile s)
    (start : Cursor profile s 21 u) (dst : u.readReg64 .x1 = output s)
    (link : u.readReg64 .lr = continuation s) :
    Segment profile s.pc (continuation s) u (tail4 s) (returned4 s u) ∧ Frame s (returned4 s u) := by
  obtain ⟨c22, ip⟩ := cursor_str entry start .W32 (.gpr 11) 16 (by decide) dst (by decide) rfl
  change Cursor profile s 22 (wrote4 s u) at c22
  obtain ⟨c23, kind⟩ := cursor_mov entry c22 .W64 9 4 (by decide) rfl
  change Cursor profile s 23 (tagged4 s u) at c23
  have out : (tagged4 s u).readReg64 .x1 = output s := dst
  obtain ⟨c24, publish⟩ := cursor_str entry c23 .X64 (.gpr 9) 8 (by decide) out (by decide) rfl
  change Cursor profile s 24 (marked4 s u) at c24
  obtain ⟨c25, success⟩ := cursor_mov entry c24 .W64 0 1 (by decide) rfl
  have ret : c25.state.readReg64 .lr = continuation s := link
  have done := cursor_return entry c25 ret (by decide) rfl
  exact ⟨ip.append (kind.append (publish.append (success.append done))), c25.frame⟩

def loaded6 (s u : State) : State :=
  writeAt (u.writeReg64 (.gpr 11) (s.mem.read64 (input s + 8#64))) 12
    (s.mem.read64 (input s + 16#64)) (sitePC s.pc 27)

def wrote6 (s u : State) : State :=
  memoryAt (loaded6 s u) ((u.mem.write64 (output s + 16#64) (s.mem.read64 (input s + 8#64))).write64
    (output s + 24#64) (s.mem.read64 (input s + 16#64))) (sitePC s.pc 28)

def tagged6 (s u : State) : State := writeAt (wrote6 s u) 9 6 (sitePC s.pc 29)

def marked6 (s u : State) : State :=
  memoryAt (tagged6 s u) (mem6 u.mem (output s) (s.mem.read64 (input s + 8#64))
    (s.mem.read64 (input s + 16#64))) (sitePC s.pc 30)

def returned6 (s u : State) : State :=
  (writeAt (marked6 s u) 0 1 (sitePC s.pc 31)).setPC (continuation s)

theorem finish6 {profile : Profile} {s u : State} (entry : Entry profile s)
    (start : Cursor profile s 26 u) (src : u.readReg64 .x0 = input s) (dst : u.readReg64 .x1 = output s)
    (link : u.readReg64 .lr = continuation s) :
    Segment profile s.pc (continuation s) u (tail6 s) (returned6 s u) ∧ Frame s (returned6 s u) := by
  obtain ⟨c27, read⟩ := cursor_ldr_pair entry start 11 12 8 (by decide) src (by decide) rfl
  change Cursor profile s 27 (loaded6 s u) at c27
  obtain ⟨c28, ip⟩ := cursor_str_pair entry c27 (.gpr 11) (.gpr 12) 16 (by decide) dst (by decide) rfl
  change Cursor profile s 28 (wrote6 s u) at c28
  obtain ⟨c29, kind⟩ := cursor_mov entry c28 .W64 9 6 (by decide) rfl
  change Cursor profile s 29 (tagged6 s u) at c29
  obtain ⟨c30, publish⟩ := cursor_str entry c29 .X64 (.gpr 9) 8 (by decide) dst (by decide) rfl
  change Cursor profile s 30 (marked6 s u) at c30
  obtain ⟨c31, success⟩ := cursor_mov entry c30 .W64 0 1 (by decide) rfl
  have ret : c31.state.readReg64 .lr = continuation s := link
  have done := cursor_return entry c31 ret (by decide) rfl
  exact ⟨read.append (ip.append (kind.append (publish.append (success.append done)))), c31.frame⟩

def returned0 (s u : State) : State :=
  (writeAt u 0 0 (sitePC s.pc 33)).setPC (continuation s)

theorem finish0 {profile : Profile} {s u : State} (entry : Entry profile s)
    (start : Cursor profile s 32 u) (link : u.readReg64 .lr = continuation s) :
    Segment profile s.pc (continuation s) u (tail0 s) (returned0 s u) ∧ Frame s (returned0 s u) := by
  obtain ⟨c33, failure⟩ := cursor_mov entry start .W64 0 0 (by decide) rfl
  have ret : c33.state.readReg64 .lr = continuation s := link
  have done := cursor_return entry c33 ret (by decide) rfl
  exact ⟨failure.append done, c33.frame⟩

end Discv5.ShellEndpoint.ARM64
