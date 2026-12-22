import ImportedProofs.Secp256k1Sign.StepPeerData
import ImportedProofs.Secp256k1Sign.StepPacketResumeARM64
import Equal.Discv5OnAddNodeARM64

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)


set_option maxRecDepth 48000
set_option maxHeartbeats 4900000

/-- Host mappings and frame resources for the node admission handler. -/
structure StepHost (l : Layout) (s : State) (images : Binding) where
  valid : l.Valid
  save : SaveEntry s
  target : l.target = .arm64
  sp : s.sp = l.sp
  grant : s.mem.canRead (l.event.base+16#64) 8 = true
  read : ∀ a, l.stack.Contains a → s.mem.canRead a 1 = true
  text : (callerCode s).Disjoint l.workspace
  textStack : (callerCode s).Disjoint l.stack
  textState : (callerCode s).Disjoint l.stateRegion
  copy : CopyLoad l s
  decoder : DecodeLoad l s (deployment l s images)
  node : NodeLoad l s
  returnSite : ReturnLoad l s

variable {l : Layout} {s : State} {images : Binding}
variable {buf : OnDatagram.Buffers} {size : Nat} {linkMode : Step.ARM64.LinkLayout}
  {origin : Address}

def StepHost.entry (h : StepHost l s images)
    (entered : Step.ARM64.Entered linkMode origin buf (.addNode l.wire) size s)
    (scratch : buf.scratch = l.workspace.base) (ptr : buf.event = l.event.base) :
    Entry l s images := by
  obtain ⟨event,_,len,data⟩ := entered.data.peer_data ptr
  have work := entered.work.trans scratch
  exact ⟨h.valid,
    ⟨h.save, h.target, h.sp, work, event, len, h.grant, h.read⟩,
    data,
    h.text,
    h.textStack,
    h.textState,
    h.copy,
    h.decoder,
    h.node,
    h.returnSite⟩

end Discv5.OnAddNode.ARM64
