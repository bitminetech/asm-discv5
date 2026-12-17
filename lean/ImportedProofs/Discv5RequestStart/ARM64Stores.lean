import ImportedProofs.Discv5RequestDispatch.ARM64Store
import ImportedProofs.Discv5RequestDispatch.Patch
import ImportedProofs.Discv5RequestStart.Install
import ImportedProofs.Discv5RequestStart.ARM64Zero
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


theorem expiry_patch (base now : Address) (s : State) :
    Patch l code s.mem (refreshed base (record l j.val).base now s).mem j 128 8 (now+1000) :=
  RequestDispatch.ARM64.store8 s.mem ((record l j.val).base+128) (now+1000)

theorem tag_patch (base prev : Address) (s : State) :
    Tagged l code j (prev+1) s.mem (tagged base l.state (record l j.val).base prev s).mem := by
  let r := s.mem.write64 (l.state+176) (prev+1)
  exact ⟨r,
    RequestDispatch.ARM64.store8 s.mem (l.state+176) (prev+1),
    RequestDispatch.ARM64.store8 r ((record l j.val).base+104) (prev+1)⟩

theorem kind_patch (base v : Address) (s : State) :
    Classified l code j v s.mem (typed base (record l j.val).base v s).mem := by
  let r := s.mem.write8 ((record l j.val).base+124) ((1#64).truncate 8)
  let t := r.write8 ((record l j.val).base+125) (v.truncate 8)
  let u := t.write8 ((record l j.val).base+126) ((v >>> 8).truncate 8)
  exact ⟨r,t,u,
    RequestDispatch.ARM64.store1 s.mem ((record l j.val).base+124) 1,
    RequestDispatch.ARM64.store1 r ((record l j.val).base+125) v,
    RequestDispatch.ARM64.store1 t ((record l j.val).base+126) (v >>> 8),
    RequestDispatch.ARM64.store1 u ((record l j.val).base+127) (v >>> 16)⟩

theorem distances_patch (base count v : Address) (s : State) :
    Distances l code j count v s.mem (packed base (record l j.val).base count v s).mem := by
  let r := s.mem.write8 ((record l j.val).base+136) (count.truncate 8)
  let t := r.write32 ((record l j.val).base+140) (v.truncate 32)
  exact ⟨r,t,
    RequestDispatch.ARM64.store1 s.mem ((record l j.val).base+136) count,
    RequestDispatch.ARM64.store4 r ((record l j.val).base+140) v,
    RequestDispatch.ARM64.store2 t ((record l j.val).base+144) (v >>> 32)⟩

end Discv5.RequestStart.ARM64
