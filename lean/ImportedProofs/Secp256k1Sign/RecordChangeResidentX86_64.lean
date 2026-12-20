import ImportedProofs.Secp256k1Sign.RecordChangeRetain
import ImportedProofs.Secp256k1Sign.RecordChangePrepareX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild.Change (covers Retained)
open Discv5.Baseline (Address Region)
open X86

set_option maxHeartbeats 4000000
set_option maxRecDepth 42000

variable {live : Address → Prop} {m n : Mem}

theorem text_bytes (h : Retained live m.read n.read) {r : Region} (text : covers live r.base r.size) :
    (List.range r.size).map (fun i => UInt8.ofBitVec (n.read (r.base + BitVec.ofNat 64 i))) =
    (List.range r.size).map (fun i => UInt8.ofBitVec (m.read (r.base + BitVec.ofNat 64 i))) := by
  apply List.map_congr_left
  intro j hj
  rw [h _ (text j (List.mem_range.mp hj))]

namespace EntryAccess
open Discv5.EntrySet.X86_64

theorem Grant.rebase {l : Layout} {g : Grants} (a : Grant g m l)
    (h : Retained live m.read n.read)
    (code0 : covers live l.callerCode.base l.callerCode.size)
    (code1 : covers live l.copyCode.base l.copyCode.size) :
    Grant g n l := by
  refine ⟨?_,?_,a.below,a.stackLower,a.stackUpper,a.stackAligned,
    a.stateValid,a.textValid,a.textSeparate,a.readValid,a.readGranted,a.readCanonical,
    a.writeGranted,a.textGranted,a.stackApart,a.tableApart,a.returnOutside,a.returnExecutable,
    a.returnCanonical⟩
  · exact (text_bytes (r := l.callerCode) h code0).trans a.callerImage
  · exact (text_bytes (r := l.copyCode) h code1).trans a.copyImage

end EntryAccess

namespace EndpointAccess
open Discv5.SetEndpoint.X86_64

theorem Grant.rebase {l : Layout} {g : Grants} (a : Grant g m l)
    (h : Retained live m.read n.read)
    (code0 : covers live l.callerCode.base l.callerCode.size)
    (code1 : covers live l.entryCode.base l.entryCode.size)
    (code2 : covers live l.copyCode.base l.copyCode.size)
    (code3 : covers live l.storeCode.base l.storeCode.size)
    (constants : ∀ d ∈ literalBindings, covers live (literalRegion l.ip d).base d.2.length) :
    Grant g n l := by
  refine ⟨?_,?_,?_,?_,?_,a.below,
    a.stackLower,a.stackUpper,a.stackAligned,a.stateValid,a.textValid,a.readValid,
    a.readGranted,a.readCanonical,a.writeGranted,a.textGranted,a.stackApart,a.tableApart,
    a.returnOutside,a.returnExecutable,a.returnCanonical⟩
  · exact (text_bytes (r := l.callerCode) h code0).trans a.callerImage
  · exact (text_bytes (r := l.entryCode) h code1).trans a.entryImage
  · exact (text_bytes (r := l.copyCode) h code2).trans a.copyImage
  · exact (text_bytes (r := l.storeCode) h code3).trans a.storeImage
  · exact fun d hd j hj => (h _ (constants d hd j hj)).trans (a.constants d hd j hj)

end EndpointAccess

end Discv5.RecordChange.X86_64
