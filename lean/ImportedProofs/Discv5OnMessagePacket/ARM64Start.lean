import ImportedProofs.Discv5OnMessagePacket.ARM64Choice
import ImportedProofs.Discv5OnMessagePacket.ARM64Leave
import ImportedProofs.Discv5OnMessagePacket.Intact

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open Discv5.Bucket.ARM64 (stack setupTrace pushed savedBytes saved_length)

def beginTrace (s : State) := setupTrace s

theorem begin_packet {s : State} {l : Layout} {d : SendMessage.Input}
    (v : l.Valid d) (arch : l.isa = .arm64) (origin : s.sp = l.sp)
    (entry : SaveEntry s)
    (arg : s.readReg64 .x0 = l.scratch.base) :
    let t := pushed s 6
    Replay s.pc (continuation s) s (beginTrace s) t ∧
    Cursor s (entrySite .session) t ∧ t.sp = resumeSP l ∧
    Before l.scratch.base 0 t .session ∧ Intact l s.mem t.mem := by
  have top : (stack s).base = resumeSP l := by
    rw [stack,origin,resumeSP,saveDepth,arch]
  have sub (q : Address) (h : (stack s).Contains q) : l.stack.Contains q := by
    apply (saves_inside v).2
    change (stack s).base.toNat ≤ q.toNat ∧ q.toNat < (stack s).base.toNat + 96 at h
    rw [top] at h
    change (resumeSP l).toNat ≤ q.toNat ∧ q.toNat < (resumeSP l).toNat + (saveDepth l + l.linkBytes)
    have size : saveDepth l = 96 := by rw [saveDepth,arch]
    omega
  obtain ⟨pc,ptr,mem,live,work,_⟩ := setup_cursor s
  refine ⟨setup entry,⟨pc,live.trans entry.running,?_⟩,ptr.trans top,work.trans arg,?_⟩
  · rw [mem]
    exact caller_image_after_pushes entry (by rw [saved_length])
  · intro q h
    rw [mem]
    apply Crypto.ARM64.Imported.read8_of_cell
    exact stack_prefix_outside (bytes := savedBytes s 6) entry (by rw [saved_length])
      (fun st => packet_stack v h (sub _ st))

end Discv5.OnMessagePacket.ARM64
