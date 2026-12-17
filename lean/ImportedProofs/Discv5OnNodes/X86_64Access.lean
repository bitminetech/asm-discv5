import ImportedProofs.Discv5OnNodes.X86_64Post
import ImportedProofs.Discv5OnNodes.X86_64PassB

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.NodeAdd.X86_64 (Access continuation Nonvolatile platformState spills)
open Discv5.Bucket.X86_64 (read_word_unchanged)
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)
open Discv5.OnAddNode (Target)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

structure VisitText (s : Cpu) : Prop where
  ownImage : ImageLoaded s.rip s.mem
  codeValid : (callerCode s).Valid
  stackSeparate : (stack s).Disjoint (callerCode s)
  returnOutside : ¬(callerCode s).Contains (continuation s)

structure VisitAccess (l : Layout) (s : Cpu) : Prop where
  text : VisitText s
  canonicalExit : canonical (sitePC s.rip 96) = true
  canonicalReturn : canonical (continuation s) = true

structure VisitLoad {l : Layout} (d : Descriptor l) (s : Cpu) (mode : LinkLayout) where
  text : (callerCode s).Disjoint l.workspace
  textStack : (callerCode s).Disjoint l.stack
  textState : (callerCode s).Disjoint l.stateRegion
  copyValid : canonical (childPC s.rip .copy) = true
  decodeValid : canonical (childPC s.rip .decode) = true
  copyGrants : Copy.X86_64.Grants
  copy : CopyLoad l copyGrants s
  decoder : DecodeLoad l s (deployment l s mode)
  returnSite : ReturnLoad l s
  filter : AdmitLoad l s
  writes : WriteLoad d s

structure VisitHost (l : Layout) (s : Cpu) (mode : LinkLayout) (parsed : OnNodes.Parsed l) where
  access : VisitAccess l s
  short : ∀ d, parsed.item = some d → canonical (sitePC s.rip 21) = true
  load : ∀ d : Descriptor l, parsed.item = some d → d.wire.size ≤ 300 → VisitLoad d s mode

end Discv5.NodesRecord.X86_64
