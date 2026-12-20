import ImportedProofs.Secp256k1Sign.RecordChangeRetain
import ImportedProofs.Secp256k1Sign.RecordChangePrepareRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild.Change (covers Retained)
open Discv5.Baseline (Address Region)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxHeartbeats 4000000
set_option maxRecDepth 42000

variable {live : Address → Prop} {m n : Machine} {p : Placement}

namespace EntryAccess
open Discv5.EntrySet.RISCV64

theorem Grant.rebase {l : Layout} (a : Grant p m l)
    (h : Retained live (view p m).byteAt (view p n).byteAt)
    (code0 : covers live l.ip (Discv5.EntrySet.RISCV64.image).length)
    (code1 : covers live (copyPC l.ip) (Discv5.Copy.Image.riscv64).length) :
    Grant p n l := by
  refine ⟨?_,?_,a.textValid,a.textDisjoint,a.alignment,a.calleeBelow,
    a.copyAlignment,a.stackBelow,a.stackAligned,a.stateValid,a.stateAligned,a.readValid,
    a.stackApart,a.tableApart,a.linkAligned,a.linkExecutable,a.linkOutside⟩
  · exact fun j hj => (h _ (code0 j hj)).trans (a.loaded j hj)
  · exact fun j hj => (h _ (code1 j hj)).trans (a.copyLoaded j hj)

end EntryAccess

namespace EndpointAccess
open Discv5.SetEndpoint.RISCV64

theorem Grant.rebase {l : Layout} (a : Grant p m l)
    (h : Retained live (view p m).byteAt (view p n).byteAt)
    (code0 : covers live l.ip (Discv5.SetEndpoint.RISCV64.image).length)
    (code1 : covers live (entrySetPC l.ip) (Discv5.EntrySet.Image.riscv64).length)
    (code2 : covers live (Discv5.EntrySet.RISCV64.copyPC (entrySetPC l.ip)) (Discv5.Copy.Image.riscv64).length)
    (code3 : covers live (storeBEPC l.ip) ((Discv5.StoreBE.RISCV64.imageBytes.map UInt8.ofBitVec)).length)
    (constants : ∀ d ∈ literalBindings, covers live (literalRegion l.ip d).base d.2.length) :
    Grant p n l := by
  refine ⟨?_,?_,?_,?_,?_,a.textValid,
    a.below,a.alignment,a.stackBelow,a.stackAligned,a.stateValid,a.stateAligned,
    a.endpointAligned,a.readValid,a.stackApart,a.tableApart,a.linkAligned,a.linkExecutable,
    a.linkOutside⟩
  · exact fun j hj => (h _ (code0 j hj)).trans (a.callerLoaded j hj)
  · exact fun j hj => (h _ (code1 j hj)).trans (a.entryLoaded j hj)
  · exact fun j hj => (h _ (code2 j hj)).trans (a.copyLoaded j hj)
  · exact fun j hj => (h _ (code3 j hj)).trans (a.storeLoaded j hj)
  · exact fun d hd j hj => (h _ (constants d hd j hj)).trans (a.constants d hd j hj)

end EndpointAccess

end Discv5.RecordChange.RISCV64
