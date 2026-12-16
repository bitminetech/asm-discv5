import ImportedProofs.Discv5NodesRecord.ARM64Stable
import Proofs.Discv5NodesRecordARM64Skip
import Proofs.Discv5NodesRecordARM64Large
import Equal.Discv5CopyARM64

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

/-- A list descriptor certified by the parser, its accessible bytes, and
    the loader grants for the copy and authenticated decoder. -/
structure FrontLoad {l : Layout} (d : Descriptor l) (s : State) (images : Binding) where
  valid : l.Valid
  header : HeaderEntry l s
  input : WireBytes d s.mem.read8
  readLength : s.mem.canRead (l.item.base+16#64) 8 = true
  length : s.mem.read64 (l.item.base+16#64) = d.length
  readOffset : s.mem.canRead (l.item.base+8#64) 8 = true
  offset : s.mem.read64 (l.item.base+8#64) = BitVec.ofNat 64 d.payload
  text : (callerCode s).Disjoint l.workspace
  textStack : (callerCode s).Disjoint l.stack
  textState : (callerCode s).Disjoint l.stateRegion
  copy : CopyLoad l s
  decoder : DecodeLoad l s (deployment l s images)
  returnSite : ReturnLoad l s

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding}

/-- Retired wrapper segments stop at the actual linked child, then resume
    from the callee's machine state. A copied record is never assumed. -/
structure Front (e : FrontLoad d s images) (bytes : List Copy.ARM64.Observation) (events : List InstructionObservation)
    (u : State) where
  a : State
  b : State
  start : State
  activation : start = invoke l s.pc b
  small : d.wire.size ≤ 300
  before : Replay s.pc (continuation s) s (arriveTrace d s) a
  copySite : CopySite d s a
  copyEntry : Copy.ARM64.Entry a
  copied : Copy.ARM64.Completed a b bytes
  copyCount : bytes.length = Target.arm64.copySteps d.wire.size
  next : Replay s.pc (continuation s) b (invokeTrace l s.pc) start
  decodeSite : DecodeSite d s start
  decoder : Invocation (deployment l s images)
  cpuAt : decoder.cpu = start
  offset : decoder.off = 24
  wire : decoder.wire = d.wire
  ran : decoder.Scheduled (stationary (deployment l s images).scope) 0 events u
  done : let env := deployment l s images
    ScheduledResult env.base env.target env.scratch env.out d.wire (stationary env.scope) 0 start events u
  resumed : DecodeResume d s u

theorem front (e : FrontLoad d s images) (small : d.wire.size ≤ 300) :
    ∃ bytes events u, Nonempty (Front e bytes events u) := by
  obtain ⟨a,b,start,bytes,activation,before,copySite,ready,copied,count,next,site⟩ :=
    prelude ARM64.discv5_copy.equal e.valid e.header small e.readLength e.length
      e.readOffset e.offset e.input e.text e.copy
  obtain ⟨decoder,u,events,cpuAt,off,wire,path,done,resume⟩ :=
    decoder_run site e.valid e.header small e.decoder
  exact ⟨bytes,events,u,⟨⟨a,b,start,activation,small,before,copySite,ready,copied,count,next,site,
    decoder,cpuAt,off,wire,path,done,resume⟩⟩⟩

end Discv5.NodesRecord.ARM64
