import ImportedProofs.Discv5RequestDispatch.RISCV64Linear
import ImportedProofs.Discv5RequestDispatch.Patch
import ImportedProofs.Discv5RequestStart.Install
import ImportedProofs.Discv5RequestStart.RISCV64Zero
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}


theorem expiry_patch (base now : Address) (s : Machine) (g : Space l i code) (linear : Linear p l code) :
    Patch l code (ramView p s) (ramView p (refreshed p base (record l j.val).base now s)) j 128 8 (now+1000) :=
  RequestDispatch.RISCV64.store8 s ((record l j.val).base+128) (now+1000) (linear.slot g j 128 8 (by decide) (by decide) (by decide))

theorem tag_patch (base prev : Address) (s : Machine) (g : Space l i code) (linear : Linear p l code) :
    Tagged l code j (prev+1) (ramView p s) (ramView p (tagged p base l.state (record l j.val).base prev s)) := by
  let r := Bucket.RISCV64.patchWord s (p.physical (l.state+176)) (prev+1)
  exact ⟨ramView p r,
    RequestDispatch.RISCV64.store8 s (l.state+176) (prev+1) (linear.counter g),
    RequestDispatch.RISCV64.store8 r ((record l j.val).base+104) (prev+1) (linear.slot g j 104 8 (by decide) (by decide) (by decide))⟩

theorem kind_patch (base v : Address) (s : Machine) (g : Space l i code) (linear : Linear p l code) :
    Classified l code j v (ramView p s) (ramView p (typed p base (record l j.val).base v s)) := by
  let r := StoreBE.RISCV64.patchRAM s (p.physical ((record l j.val).base+124)) ((1#64).setWidth 8)
  let t := StoreBE.RISCV64.patchRAM r (p.physical ((record l j.val).base+125)) (v.setWidth 8)
  let u := StoreBE.RISCV64.patchRAM t (p.physical ((record l j.val).base+126)) ((v >>> 8).setWidth 8)
  exact ⟨ramView p r,ramView p t,ramView p u,
    RequestDispatch.RISCV64.store1 s ((record l j.val).base+124) 1 (linear.slot g j 124 1 (by decide) (by decide) (by decide)),
    RequestDispatch.RISCV64.store1 r ((record l j.val).base+125) v (linear.slot g j 125 1 (by decide) (by decide) (by decide)),
    RequestDispatch.RISCV64.store1 t ((record l j.val).base+126) (v >>> 8) (linear.slot g j 126 1 (by decide) (by decide) (by decide)),
    RequestDispatch.RISCV64.store1 u ((record l j.val).base+127) (v >>> 16) (linear.slot g j 127 1 (by decide) (by decide) (by decide))⟩

theorem distances_patch (base count v : Address) (s : Machine) (g : Space l i code) (linear : Linear p l code) :
    Distances l code j count v (ramView p s) (ramView p (packed p base (record l j.val).base count v s)) := by
  let r := StoreBE.RISCV64.patchRAM s (p.physical ((record l j.val).base+136)) (count.setWidth 8)
  let t := ENREndpoint.RISCV64.writeRAM r (p.physical ((record l j.val).base+140)) 4 (v.setWidth 32)
  exact ⟨ramView p r,ramView p t,
    RequestDispatch.RISCV64.store1 s ((record l j.val).base+136) count (linear.slot g j 136 1 (by decide) (by decide) (by decide)),
    RequestDispatch.RISCV64.store4 r ((record l j.val).base+140) v (linear.slot g j 140 4 (by decide) (by decide) (by decide)),
    RequestDispatch.RISCV64.store2 t ((record l j.val).base+144) (v >>> 32) (linear.slot g j 144 2 (by decide) (by decide) (by decide))⟩

end Discv5.RequestStart.RISCV64
