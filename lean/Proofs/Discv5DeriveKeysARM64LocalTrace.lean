import Proofs.Discv5DeriveKeysARM64Calls

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (instructionObservation InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {s t u : State} {layout : LinkLayout} {events : List InstructionObservation}

def startEvents (layout : LinkLayout) (s : State) :=
  decodedEvents entryCode s ++ [instructionObservation (Call.ecdh.instruction layout) (opening s)]

def branchEvents (t : State) :=
  decodedEvents testCode t ++ [instructionObservation statusBranch (afterTest t)]

def Setup.observations (layout : LinkLayout) (t : State) (b : Setup) :=
  decodedEvents b.code t ++ [instructionObservation (b.edge.instruction layout) (b.prepare t)]

theorem Wrapper.beginCall (w : Wrapper layout s) (h : Admitted layout s) :
    FetchedTrace (program s.pc layout) s (startEvents layout s) (ecdhEntry layout s (opening s)) := by
  have pc : s.pc = s.pc + BitVec.ofNat 64 0 := by simp
  have live : (opening s).status = .Running := h.opened.live.trans h.live
  have start := fragment_trace (body_decoded layout).1 pc w.loaded live
  have code := transferText (v := opening s) w.separate w.loaded (h.opened.outside h.geometry)
  exact start.append (call_trace .ecdh h.opened.pc code live)

theorem Wrapper.branch (w : Wrapper layout s) (e : Resumed s t) :
    FetchedTrace (program s.pc layout) t (branchEvents t) (statusRoute t) := by
  exact route_trace e.pc (transferText w.separate w.loaded e.outside) e.live

theorem Wrapper.front (w : Wrapper layout s) (h : Admitted layout s)
    (call : AtReturn layout s t events) :
    FetchedTrace (program s.pc layout) s (startEvents layout s ++ events ++ branchEvents t)
      (statusRoute t) :=
  ((w.beginCall h).append (linked_trace call.run)).append (w.branch (h.resume call))

theorem Wrapper.setup (w : Wrapper layout s) (b : Setup)
    (source : Active s t) (pc : t.pc = s.pc + BitVec.ofNat 64 b.offset)
    (step : Staged b s t (b.prepare t)) :
    FetchedTrace (program s.pc layout) t (b.observations layout t) (b.child layout s (b.prepare t)) := by
  have start := fragment_trace (b.checked layout) pc
    (transferText w.separate w.loaded source.outside) step.active.live
  have jump := call_trace b.edge step.pc (transferText w.separate w.loaded step.active.outside)
    step.active.live
  exact start.append jump

end Discv5.DeriveKeys.ARM64
