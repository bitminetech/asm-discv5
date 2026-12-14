import ImportedProofs.Discv5SendWhoareyouRISCV64.SendActionComplete
import ImportedProofs.Discv5SendWhoareyouRISCV64.SendQueueRun

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access)
open Discv5.RISCV64.LinuxRAM
open Discv5.Reseed.RISCV64 (Populated PeerWrite TranslatedMemory ScheduledCopyPath applyHistory applyHistory_regs)
open Discv5.SendPacket.RISCV64
open NativeAction (split_stream history_link)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

/-- A single stream of writes is consumed in retirement order. Nested
    invocations run on the resulting machine and return to their actual PCs. -/
inductive ScheduledQueue (layout : TranslatedMemory) (ordinary : Address → Prop) (base : Address)
    (s : Machine) : List (Option (PeerWrite layout ordinary)) → Transcript → Machine → Prop where
  | dropped {a b c t h i j k before action branch after} :
      ScheduledQueueBody layout ordinary base (link s) s h before a →
      a.regs.get? .PC = some (actionPC base) → link a = actionResume base →
      NativeAction.Scheduled layout ordinary (actionPC base) a i action b →
      b.regs.get? .x10 = some 0#64 →
      ScheduledQueueBody layout ordinary base (link s) b j branch c → branch.length = 1 →
      c.regs.get? .PC = some (copyResume base) →
      ScheduledQueueBody layout ordinary base (link s) c k after t →
      t.regs.get? .PC = some (link s) →
      ScheduledQueue layout ordinary base s (h ++ i ++ j ++ k) ⟨before, action, branch, [], [], [], after⟩ t
  | emitted {a b c d e f t h i j k l m n before action identifier copyId record copyRecord after} :
      ScheduledQueueBody layout ordinary base (link s) s h before a →
      a.regs.get? .PC = some (actionPC base) → link a = actionResume base →
      NativeAction.Scheduled layout ordinary (actionPC base) a i action b →
      b.regs.get? .x10 ≠ some 0#64 →
      ScheduledQueueBody layout ordinary base (link s) b j identifier c →
      c.regs.get? .PC = some (copyPC base) → Discv5.Copy.RISCV64.link c = endpointResume base →
      ScheduledCopyPath layout ordinary (copyPC base) c k copyId d →
      d.regs.get? .PC = some (endpointResume base) →
      ScheduledQueueBody layout ordinary base (link s) d l record e →
      e.regs.get? .PC = some (copyPC base) → Discv5.Copy.RISCV64.link e = copyResume base →
      ScheduledCopyPath layout ordinary (copyPC base) e m copyRecord f →
      f.regs.get? .PC = some (copyResume base) →
      ScheduledQueueBody layout ordinary base (link s) f n after t →
      t.regs.get? .PC = some (link s) →
      ScheduledQueue layout ordinary base s (h ++ i ++ j ++ k ++ l ++ m ++ n)
        ⟨before, action, identifier, copyId, record, copyRecord, after⟩ t

theorem queue_start_schedule {p : Placement} {s t v : Machine} {actual : Nat} {base : Address}
    {layout : TranslatedMemory} {ordinary : Address → Prop} {trace : Transcript}
    (entry : Entry p actual s base) (done : Completed base s t trace) (live : Populated s)
    (loan : QueuePeerLoan p s base layout ordinary)
    (called : Discv5.Action.RISCV64.Completed (actionPC base) (actionStart p s base) v trace.action)
    (h i : List (Option (PeerWrite layout ordinary)))
    (hlen : h.length = trace.before.length) (ilen : i.length = trace.action.length) :
    ScheduledQueueBody layout ordinary base (link s) s h trace.before
      (applyHistory h.reverse (actionStart p s base)) ∧
    NativeAction.Scheduled layout ordinary (actionPC base) (applyHistory h.reverse (actionStart p s base))
      i trace.action (applyHistory (i.reverse ++ h.reverse) v) ∧ QueueState p s v := by
  have shape := (execution_facts RISCV64.discv5_action.equal RISCV64.discv5_copy.equal entry done).2
  have safe := (RISCV64.discv5_send_packet.equal.memorySafety _ _ _ _ _ _ entry done).1
  have first := (prepare_action entry).1
  rw [← shape.start] at first
  obtain ⟨path, ready⟩ := schedule_queue_segment entry ⟨.refl p s, live⟩ shape safe first
    (fun _ hit => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hit)))
    loan h [] hlen
  simp only [applyHistory, List.append_nil] at path
  exact ⟨path, NativeAction.schedule_action entry loan ready called safe.2.1 i h.reverse ilen⟩

theorem history_copy_link {layout : TranslatedMemory} {ordinary : Address → Prop}
    (h : List (Option (PeerWrite layout ordinary))) (s : Machine) :
    Discv5.Copy.RISCV64.link (applyHistory h s) = Discv5.Copy.RISCV64.link s := by
  unfold Discv5.Copy.RISCV64.link
  rw [applyHistory_regs]

end Discv5.SendWhoareyou.RISCV64
