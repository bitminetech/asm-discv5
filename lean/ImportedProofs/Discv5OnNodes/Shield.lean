import Proofs.Discv5NodesRecordReturn
import Proofs.Discv5NodesRecordState
import Proofs.Discv5NodesRecordSnapshot

namespace Discv5.OnNodes
open Discv5.Baseline
open NodesRecord (Layout Outside StateWrite WorkWrite)
open OnAddNode (window window_base)

variable {l : Layout} {a : Address}

def PreservedByte (l : Layout) (a : Address) := Outside l a ∧ ¬l.stack.Contains a ∧
  (l.workspace.Contains a ∨ l.stateRegion.Contains a)

theorem workspace_safe (v : l.Valid) (inside : l.workspace.Contains a)
    (free : ¬WorkWrite l a) : PreservedByte l a := by
  have away := v.workspaceStack a inside
  obtain ⟨_,link,child,_⟩ := Layout.stack_partition v
  exact ⟨⟨fun h => free h.2,fun h => v.stateWorkspace a h.1 inside,v.workspaceActions a inside,
    fun h => away (child.2 a h),fun h => away (link.2 a h)⟩,away,.inl inside⟩

theorem context_safe (v : l.Valid) (hit : l.context.Contains a) : PreservedByte l a := by
  apply workspace_safe v ((Layout.context_inside v).2 a hit)
  obtain ⟨out,_,record,view,decoder,_⟩ := Layout.partition v
  rintro (x | x | x | x)
  · exact record a hit x
  · exact decoder a hit x
  · exact out a hit x
  · exact view a hit x

theorem message_safe (v : l.Valid) (hit : l.message.Contains a) : PreservedByte l a := by
  apply workspace_safe v ((Layout.message_inside v).2 a hit)
  obtain ⟨_,_,_,_,_,_,out,_,_,_,_,record,view,decoder,_⟩ := Layout.partition v
  rintro (x | x | x | x)
  · exact record a hit x
  · exact decoder a hit x
  · exact out a x hit
  · exact view a hit x

theorem descriptors_safe (v : l.Valid) (hit : l.items.Contains a) : PreservedByte l a := by
  apply workspace_safe v ((Layout.items_inside v).2 a hit)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,out,_,_,_,_,_,_,record,_,view,decoder⟩ := Layout.partition v
  rintro (x | x | x | x)
  · exact record a x hit
  · exact decoder a x hit
  · exact out a x hit
  · exact view a x hit

theorem state_safe (v : l.Valid) (inside : l.stateRegion.Contains a)
    (free : ¬StateWrite l a) : PreservedByte l a := by
  have away := v.stateStack a inside
  obtain ⟨_,link,child,_⟩ := Layout.stack_partition v
  exact ⟨⟨fun h => v.stateWorkspace a inside h.1,fun h => free h.2,v.stateActions a inside,
    fun h => away (child.2 a h),fun h => away (link.2 a h)⟩,away,.inr inside⟩

/-- Neither the local identity and generator nor the session and request
    tables overlap the refresh timer, node table or selected lookup writes. -/
theorem stable_state (v : l.Valid) (inside : l.stateRegion.Contains a)
    (safe : a.toNat < l.state.toNat + 168 ∨
      l.state.toNat + 200112 ≤ a.toNat ∧ a.toNat < l.state.toNat + 238000) :
    PreservedByte l a := by
  apply state_safe v inside
  rintro (timer | table | ⟨idx,slot,hit⟩)
  · have loc : (window l.state 168 8).base.toNat = l.state.toNat + 168 :=
      window_base v.stateValid (by change 168 < 245392; decide : 168 < l.stateRegion.size)
    rw [Region.Contains,loc] at timer
    change _ ∧ a.toNat < l.state.toNat + 168 + 8 at timer
    omega
  · have loc : l.table.base.toNat = l.state.toNat + 2096 :=
      window_base v.stateValid (by change 2096 < 245392; decide : 2096 < l.stateRegion.size)
    rw [Region.Contains,loc] at table
    change _ ∧ a.toNat < l.state.toNat + 2096 + 198016 at table
    omega
  · obtain ⟨counter,peers,_⟩ := Layout.lookup_writes v slot
    have row := hit.elim (counter.2 a) (peers.2 a)
    obtain ⟨_,origin,addr,_⟩ := Layout.lookup_bounds v slot
    have lo := row.1
    rw [origin,addr] at lo
    omega

end Discv5.OnNodes
