import Proofs.Discv5NodesRecordStack
import Proofs.Discv5NodesRecordAdmission
import Proofs.Discv5OnAddNodeTable

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Target Inside window window_base window_inside opposite below_base)

namespace Layout

/-- The OnAddNode routing lemmas use an extra disjoint region only for
geometry. Its event is never read by NodeAdd. An aligned subregion of the
protected caller text witnesses that separation without imposing extra
space on the action queue. No data or write grant is made for that region. -/
structure ProtectedText (l : Layout) (code : Region) : Prop where
  valid : code.Valid
  size : 336 ≤ code.size
  work : l.workspace.Disjoint code
  state : l.stateRegion.Disjoint code
  stack : code.Disjoint l.stack

def alignSkip (code : Region) := (8 - code.base.toNat % 8) % 8

def bias (t : Target) := frameBytes t - t.localBytes

def routing (l : Layout) (wire : ByteArray) (code : Region) : OnAddNode.Layout :=
  ⟨l.target,l.workspace,window code.base (alignSkip code) 328,l.state,
    l.sp - BitVec.ofNat 64 (bias l.target),wire⟩

variable {l : Layout} {wire : ByteArray} {code : Region}

theorem routing_child (l : Layout) (wire : ByteArray) (code : Region) :
    (l.routing wire code).childSP = l.childSP := by
  have eq : bias l.target + (l.target.localBytes + l.target.linkBytes) =
      frameBytes l.target + l.target.linkBytes := by cases l.target <;> rfl
  simp only [OnAddNode.Layout.childSP,routing,childSP,BitVec.sub_sub,← BitVec.ofNat_add,eq]

theorem routing_stack (l : Layout) (wire : ByteArray) (code : Region) :
    (l.routing wire code).stack.base = l.stack.base ∧
    (l.routing wire code).stack.size ≤ l.stack.size := by
  have eq : bias l.target + l.target.below = depth l.target := by cases l.target <;> rfl
  simp only [OnAddNode.Layout.stack,routing,stack,OnAddNode.belowSP,BitVec.sub_sub,← BitVec.ofNat_add,eq]
  exact ⟨trivial,by omega⟩

theorem routing_valid (v : l.Valid) (small : wire.size ≤ 300) (text : l.ProtectedText code) :
    (l.routing wire code).Valid := by
  have skip : alignSkip code < 8 := Nat.mod_lt _ (by decide)
  have room := text.size
  have event : Inside (l.routing wire code).event code :=
    window_inside text.valid (by omega) (by omega)
  have offset := window_base text.valid (off := alignSkip code) (by omega)
  have eq : bias l.target + l.target.below = depth l.target := by cases l.target <;> rfl
  have stackRoom := v.stackRoom
  have sp : (l.routing wire code).sp.toNat = l.sp.toNat - bias l.target :=
    below_base (by omega)
  have stack (a : Address) (h : (l.routing wire code).stack.Contains a) : l.stack.Contains a := by
    obtain ⟨base,width⟩ := routing_stack l wire code
    unfold Region.Contains at *
    rw [base] at h
    omega
  refine ⟨v.workspaceValid,v.workspaceRoom,v.workspaceAligned,event.1,?_,by change 328 % 8 = 0; decide,?_,
    v.stateValid,v.stateAligned,?_,?_,?_,opposite v.stateWorkspace,?_,?_,?_,?_⟩
  · change 24 + wire.size ≤ 328
    omega
  · change (code.base + BitVec.ofNat 64 (alignSkip code)).toNat % 8 = 0
    rw [offset]
    unfold alignSkip
    omega
  · rw [sp]
    change l.target.below ≤ _
    omega
  · rw [sp]
    have align := v.stackAligned
    change _ % 16 = l.target.linkBytes
    have aligned : bias l.target % 16 = 0 := by cases l.target <;> rfl
    omega
  · exact fun a ha hb => text.work a ha (event.2 a hb)
  · exact fun a ha hb => v.workspaceStack a ha (stack a hb)
  · exact fun a ha hb => text.state a ha (event.2 a hb)
  · exact fun a ha hb => v.stateStack a ha (stack a hb)
  · exact fun a ha hb => text.stack a (event.2 a ha) (stack a hb)

end Layout
end Discv5.NodesRecord
