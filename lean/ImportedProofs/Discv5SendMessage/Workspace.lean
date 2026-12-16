import ImportedProofs.Discv5SendMessage.Regions
import ImportedProofs.Discv5SendMessage.Stack

namespace Discv5.SendMessage.Layout
open Crypto.Baseline (Address Region)
open Crypto.Reference (ByteList)
open PacketEncode.Layout (WellLocated)

variable {l : Layout} {i : Input}

def TextSeparate (l : Layout) (text : Address → Prop) :=
  ∀ a, text a → ¬ l.stack.Contains a ∧ ¬ l.scratch.Contains a

variable (v : l.Valid i)
include v

theorem message_valid (count : Word) :
    ((l.encoder (selected i) count).messageList (packet i (material i))).WellFormed := by
  unfold material
  cases selected i with
  | none =>
    change (ByteList.mk 48 24 (probe i).message).WellFormed
    simp only [ByteList.WellFormed,probe_size]
    decide
  | some j => exact v.message

theorem destination_read (count : Word) :
    ReadLoan l (l.encoder (selected i) count).destination := by
  have eq : (l.encoder (selected i) count).destination = l.target := by
    unfold PacketEncode.Layout.destination encoder target
    cases l.origin <;> rfl
  rw [eq]
  exact target_read v

theorem packet_valid (count : Word) :
    (l.encoder (selected i) count).Valid (packet i (material i)) := by
  have hdr := header_region v
  have out := output_region v
  have dst := destination_read v count
  have key := key_read v count
  have msg := message_read v (selected i) count
  have fits : (l.encoder (selected i) count).message.bytes < 2^64 := by
    cases selected i
    · change 48 < 2^64; decide
    · change 1304 < 2^64; decide
  have skipped : ¬(l.encoder (selected i) count).recordUsed (packet i (material i)) :=
    fun h => (by decide : (0 : UInt64) ≠ 2) h.1
  refine ⟨hdr.1,dst.well,key.well,msg.well,out.1,fits,message_valid v count,
    by change 8 ≤ 1304; decide,by change 1304 < 2^64; decide,rfl,
    fun h => False.elim (skipped h),fun h => False.elim (skipped h),fun _ => rfl,?_,?_⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact msg.header
    · exact dst.header
    · exact key.header
    · exact out.2.2
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact msg.output
    · exact dst.output
    · exact key.output

theorem stack_read {r : Region} (read : ReadLoan l r) : l.frame.stack.Disjoint r := by
  rcases read.contained with state|scratch
  · exact (frame_stack v).left (state.right v.stackState)
  · exact (frame_stack v).left (scratch.right v.stackScratch)

theorem encoder_workspace (count : Word) {text : Address → Prop} (code : TextSeparate l text) :
    PacketEncode.Workspace (l.encoder (selected i) count) l.frame (packet i (material i)) text := by
  have body := frame_stack v
  have hdr := (header_region v).2
  have out := (output_region v).2.1
  have dst := destination_read v count
  have key := key_read v count
  have msg := message_read v (selected i) count
  refine ⟨packet_valid v count,frame_valid v,body.left (hdr.right v.stackScratch),
    body.left (out.right v.stackScratch),?_⟩
  intro p write read
  rcases read with program|dest|secret|plain
  · obtain ⟨stackFree,workFree⟩ := code p program
    rcases write with a|a|a
    · exact stackFree (body.2 p a)
    · exact workFree (hdr.2 p a)
    · exact workFree (out.2 p a)
  · rcases write with a|a|a
    · exact stack_read v dst p ⟨a,dest⟩
    · exact dst.header p ⟨a,dest⟩
    · exact dst.output p ⟨a,dest⟩
  · rcases write with a|a|a
    · exact stack_read v key p ⟨a,secret⟩
    · exact key.header p ⟨a,secret⟩
    · exact key.output p ⟨a,secret⟩
  · rcases write with a|a|a
    · exact stack_read v msg p ⟨a,plain⟩
    · exact msg.header p ⟨a,plain⟩
    · exact msg.output p ⟨a,plain⟩

end Discv5.SendMessage.Layout
