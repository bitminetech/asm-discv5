import ImportedProofs.Discv5OnHandshake.RouteLayout

namespace Discv5.OnHandshake
open OnAddNode (Target)
open SendMessage (Layout Within)
open OnMessagePacket (saveDepth callSP lower_stack)

def routeTarget (l : Layout) : Target := match l.isa with
  | .arm64 => .arm64
  | .x86_64 => .x86_64
  | .riscv64 => .riscv64

def route (l : Layout) (i : Input) : OnAddNode.Handshake.Layout :=
  ⟨routeTarget l,⟨l.scratch.base,l.scratch.bytes⟩,l.state,l.sp,i.record⟩

variable {l : Layout} {msg : SendMessage.Input} {i : Input}

theorem route_sp (l : Layout) (i : Input) : (route l i).childSP = callSP l := by
  cases h : l.isa <;> simp [OnAddNode.Handshake.Layout.childSP,route,routeTarget,h,
    callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,Target.localBytes,Target.linkBytes]

theorem route_depth (l : Layout) : (routeTarget l).below ≤ l.depth := by
  cases h : l.isa <;> simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,
    PacketEncode.Frame.linkSize,PacketEncode.Frame.depth,routeTarget,h,
    Target.below,Target.localBytes,Target.linkBytes,Target.decoderBytes]

theorem route_stack (v : l.Valid msg) (a : Word) (hit : (route l i).stack.Contains a) :
    l.stack.Contains a := by
  have room := v.stackRoom
  have size := route_depth l
  have upper := lower_stack v size
  have lower := lower_stack v (Nat.le_refl _)
  change (l.sp - BitVec.ofNat 64 (routeTarget l).below).toNat ≤ a.toNat ∧
    a.toNat < (l.sp - BitVec.ofNat 64 (routeTarget l).below).toNat + (routeTarget l).below at hit
  change (l.sp - BitVec.ofNat 64 l.depth).toNat ≤ a.toNat ∧
    a.toNat < (l.sp - BitVec.ofNat 64 l.depth).toNat + (l.depth + l.linkBytes)
  omega

theorem route_valid (v : l.Valid msg) (i : Input) : (route l i).Valid := by
  have link : (routeTarget l).linkBytes = l.linkBytes := by
    cases h : l.isa <;> simp [routeTarget,Layout.linkBytes,PacketEncode.Frame.linkSize,h,Target.linkBytes]
  exact ⟨v.scratch.1,v.room,v.scratch.2,v.state.1,v.state.2,(route_depth l).trans v.stackRoom,
    v.stackAlign.trans link.symm,fun a h k => v.stateScratch a ⟨k,h⟩,
    fun a h k => v.stackScratch a ⟨route_stack v a k,h⟩,fun a h k => v.stackState a ⟨route_stack v a k,h⟩⟩

end Discv5.OnHandshake
