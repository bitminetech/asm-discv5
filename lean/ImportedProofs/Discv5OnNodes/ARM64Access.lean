import ImportedProofs.Discv5OnNodes.ARM64Post
import ImportedProofs.Discv5OnNodes.ARM64PassB

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access stack continuation)
open Discv5.Copy.ARM64 (writeBytes_perm)
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)
open Discv5.OnAddNode (Target)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

structure VisitText (s : State) : Prop where
  callerImage : ImageLoaded s.pc s.mem
  callerCodeValid : (callerCode s).Valid
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  stackSeparate : (stack s).Disjoint (callerCode s)
  continuationSeparate : ¬(callerCode s).Contains (continuation s)

structure VisitAccess (l : Layout) (s : State) : Prop where
  text : VisitText s
  grant : s.mem.canRead (l.item.base) 8 = true
  read : ∀ a, l.stack.Contains a → s.mem.canRead a 1 = true

structure VisitLoad {l : Layout} (d : Descriptor l) (s : State) (images : Binding) where
  readOffset : s.mem.canRead (l.item.base+8#64) 8 = true
  text : (callerCode s).Disjoint l.workspace
  textStack : (callerCode s).Disjoint l.stack
  textState : (callerCode s).Disjoint l.stateRegion
  copy : CopyLoad l s
  decoder : DecodeLoad l s (deployment l s images)
  returnSite : ReturnLoad l s
  filter : AdmitLoad l s
  writes : WriteLoad d s

structure VisitHost (l : Layout) (s : State) (images : Binding) (parsed : OnNodes.Parsed l) where
  access : VisitAccess l s
  readLength : ∀ d, parsed.item = some d → s.mem.canRead (l.item.base+16#64) 8 = true
  load : ∀ d : Descriptor l, parsed.item = some d → d.wire.size ≤ 300 → VisitLoad d s images

end Discv5.NodesRecord.ARM64
