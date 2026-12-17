import ImportedProofs.Discv5RequestDispatch.X86_64Store
import ImportedProofs.Discv5RequestDispatch.Patch
import ImportedProofs.Discv5RequestStart.Install
import ImportedProofs.Discv5RequestStart.X86_64Zero
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}
variable {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


theorem expiry_patch (base now : Address) (s : Cpu) :
    Patch l code (byteView s.mem) (byteView (refreshed base (record l j.val).base now s).mem) j 128 8 (now+1000) :=
  RequestDispatch.X86_64.store8 s.mem ((record l j.val).base+128) (now+1000)

theorem tag_patch (base prev : Address) (s : Cpu) :
    Tagged l code j (prev+1) (byteView s.mem) (byteView (tagged base l.state (record l j.val).base prev s).mem) := by
  let r := s.mem.writeSize .q (l.state+176) (prev+1)
  exact ⟨byteView r,
    RequestDispatch.X86_64.store8 s.mem (l.state+176) (prev+1),
    RequestDispatch.X86_64.store8 r ((record l j.val).base+104) (prev+1)⟩

theorem kind_patch (base v : Address) (s : Cpu) :
    Classified l code j v (byteView s.mem) (byteView (typed base (record l j.val).base v s).mem) := by
  have shift : v >>> 8 >>> 8 = v >>> 16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp
  unfold typed
  dsimp only
  rw [shift]
  let r := s.mem.writeSize .b ((record l j.val).base+124) (Value.trunc .b 1)
  let t := r.writeSize .b ((record l j.val).base+125) (Value.trunc .b v)
  let u := t.writeSize .b ((record l j.val).base+126) (Value.trunc .b (v >>> 8))
  exact ⟨byteView r,byteView t,byteView u,
    RequestDispatch.X86_64.store1 s.mem ((record l j.val).base+124) 1,
    RequestDispatch.X86_64.store1 r ((record l j.val).base+125) v,
    RequestDispatch.X86_64.store1 t ((record l j.val).base+126) (v >>> 8),
    RequestDispatch.X86_64.store1 u ((record l j.val).base+127) (v >>> 16)⟩

theorem distances_patch (base count v : Address) (s : Cpu) :
    Distances l code j count v (byteView s.mem) (byteView (packed base (record l j.val).base count v s).mem) := by
  let r := s.mem.writeSize .b ((record l j.val).base+136) (Value.trunc .b count)
  let t := r.writeSize .d ((record l j.val).base+140) (Value.trunc .d v)
  exact ⟨byteView r,byteView t,
    RequestDispatch.X86_64.store1 s.mem ((record l j.val).base+136) count,
    RequestDispatch.X86_64.store4 r ((record l j.val).base+140) v,
    RequestDispatch.X86_64.store2 t ((record l j.val).base+144) (v >>> 32)⟩

end Discv5.RequestStart.X86_64
