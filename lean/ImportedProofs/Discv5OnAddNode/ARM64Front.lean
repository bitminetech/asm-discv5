import ImportedProofs.Discv5OnAddNode.ARM64Route

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

/-- External caller and loader grants. The event length and accessible extents
    are checked independently. The ABI stack and borrowed data remain private
    through return. Code and data grants are stable for this entire call. -/
structure Entry (l : Layout) (s : State) (images : Binding) where
  valid : l.Valid
  header : HeaderEntry l s
  input : EventBytes l s.mem.read8
  text : (callerCode s).Disjoint l.workspace
  textStack : (callerCode s).Disjoint l.stack
  textState : (callerCode s).Disjoint l.stateRegion
  copy : CopyLoad l s
  decoder : DecodeLoad l s (deployment l s images)
  node : NodeLoad l s
  returnSite : ReturnLoad l s

variable {l : Layout} {s : State} {images : Binding}

/-- Retired wrapper segments stop at the actual linked child, then resume
    from the callee's machine state. A copied record is never assumed. -/
structure Front (e : Entry l s images) (bytes : List Copy.ARM64.Observation) (events : List InstructionObservation)
    (u : State) where
  a : State
  b : State
  start : State
  setup : a = handoff l s.pc (checked l s)
  activation : start = invoke l s.pc b
  small : l.wire.size ≤ 300
  before : Replay s.pc (continuation s) s (prefixTrace l s ++ prepareTrace l s.pc) a
  copySite : CopySite l s a
  copyEntry : Copy.ARM64.Entry a
  copied : Copy.ARM64.Completed a b bytes
  copyCount : bytes.length = Target.arm64.copySteps l.wire.size
  next : Replay s.pc (continuation s) b (invokeTrace l s.pc) start
  decodeSite : DecodeSite l s start
  decoder : Invocation (deployment l s images)
  cpuAt : decoder.cpu = start
  offset : decoder.off = 24
  wire : decoder.wire = l.wire
  ran : decoder.Scheduled (stationary (deployment l s images).scope) 0 events u
  done : let d := deployment l s images
    ScheduledResult d.base d.target d.scratch d.out l.wire (stationary d.scope) 0 start events u
  resumed : DecodeResume l s u

theorem front (e : Entry l s images) (small : l.wire.size ≤ 300) :
    ∃ bytes events u, Nonempty (Front e bytes events u) := by
  obtain ⟨a,b,start,bytes,setup,activation,before,copySite,ready,copied,count,next,site⟩ :=
    prelude ARM64.discv5_copy.equal e.valid e.header small e.input e.text e.copy
  obtain ⟨decoder,u,events,cpuAt,off,wire,path,done,resume⟩ :=
    decoder_run site e.valid e.header small e.decoder
  exact ⟨bytes,events,u,⟨⟨a,b,start,setup,activation,small,before,copySite,ready,copied,count,next,site,
    decoder,cpuAt,off,wire,path,done,resume⟩⟩⟩

end Discv5.OnAddNode.ARM64
