import Proofs.Discv5ShellSendARM64MacOSLoader

namespace Discv5.ShellSend.ARM64.MacOS

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint)
open Discv5.ENREndpoint.ARM64 (read64_same)

def importTrace (_loader : Loader) (s : State) (name : Import) : List Observation :=
  stubTrace s.pc name

def importState (loader : Loader) (_env : Environment) (s : State) (name : Import) (u : State) : State :=
  afterStub s.pc name (loader.api name) u

theorem executeImport {loader table socket act s u} (entry : Entry loader table socket act s)
    (env : Environment) (phase : ErrorState) (name : Import)
    (stable : MemoryFrame loader s u) (pc : u.pc = stubPC s.pc name) (live : u.status = .Running)
    (_sp : u.sp = (frame s).base) (_lr : u.readReg64 .lr = importResume s.pc name)
    (bound : u.mem.read64 (gotSlot s.pc name) = importTarget loader s.pc name) :
    Replay env loader s.pc (continuation s) phase u (importTrace loader s name) [] phase
      (importState loader env s name u) :=
  executeStub entry env phase name stable pc live bound

end Discv5.ShellSend.ARM64.MacOS
