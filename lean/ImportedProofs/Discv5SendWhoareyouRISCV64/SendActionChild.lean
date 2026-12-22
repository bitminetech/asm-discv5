import ImportedProofs.Discv5SendWhoareyouRISCV64.SendActionSchedule
import ImportedProofs.Discv5SendWhoareyouRISCV64.SendActionLive

namespace Discv5.SendWhoareyou.RISCV64.NativeAction

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement Access observe view)
open Discv5.RISCV64.LinuxRAM
open Discv5.Action.RISCV64
open Discv5.SendPacket.RISCV64 (actionPC action_entry actionStart)
open Discv5.SetEndpoint.RISCV64 (decodeGPR)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite applyHistory applyPeer applyHistory_regs)

set_option maxRecDepth 17000
set_option maxHeartbeats 3800000

open Discv5.SendPacket.RISCV64 (prepare_action action_writes action_memory_values SafeWordEvents)
open Discv5.LogDistance.RISCV64 (link)

theorem embed_frame {p : Placement} {initial v : Machine} {actual : Nat} {root : Address}
    (entry : Discv5.SendPacket.RISCV64.Entry p actual initial root)
    (fr : Frame p (actionStart p initial root) v) :
    Discv5.SendPacket.RISCV64.Frame p initial v := by
  have ready := (prepare_action entry).2
  have kept : Discv5.SendPacket.RISCV64.Kept (actionStart p initial root) v :=
    ⟨fun r h => fr.stable.1.registers r (Bool.or_eq_false_iff.mp h).1,
      fr.stable.1.tags, fr.stable.1.effects, fr.stable.1.cycles, fr.stable.1.choices⟩
  refine ⟨⟨ready.frame.stable.1.trans kept, ready.frame.stable.2.trans fr.stable.2⟩, ?_,
    ready.frame.present.trans fr.present⟩
  intro addr outside
  apply Eq.trans (fr.outside addr _) (ready.frame.outside addr outside)
  rintro ⟨a, grant, eq⟩
  exact outside ⟨a, action_writes ready (action_memory_values entry) grant, eq⟩

theorem zero_loan {p : Placement} {initial : Machine} {actual : Nat} {root : Address}
    {layout : TranslatedMemory} {ordinary : Address → Prop}
    (entry : Discv5.SendPacket.RISCV64.Entry p actual initial root)
    (loan : QueuePeerLoan p initial root layout ordinary)
    (fits : size (actionStart p initial root) ≤ available p (actionStart p initial root))
    (peer : PeerWrite layout ordinary) :
    Discv5.Zero.RISCV64.PeerAddress (zeroPlacement p) p.ordinary (target (actionPC root))
      (entered p (actionStart p initial root) (actionPC root)) peer.physical := by
  have child := action_entry entry
  refine ⟨loan.normal peer, fun a code => (loan.outside peer a (.inl (.inr (.inl (.inr code))))).symm, ?_⟩
  intro a hit
  rw [child_output] at hit
  have write := action_writes (prepare_action entry).2 (action_memory_values entry)
    (.inr (output_owned child fits a hit))
  exact (loan.outside peer a (.inr (.inr write))).symm

theorem split_stream {α : Type} (xs : List α) (a b : Nat) (length : xs.length = a + b) :
    ∃ x y, xs = x ++ y ∧ x.length = a ∧ y.length = b :=
  ⟨xs.take a, xs.drop a, (List.take_append_drop _ _).symm,
    by rw [List.length_take]; omega, by rw [List.length_drop]; omega⟩

/-- Every segment starts at the terminal state of its predecessor. The two
    continuations are the link registers of the actual calling states. -/
inductive Scheduled (layout : TranslatedMemory) (ordinary : Address → Prop) (base : Address)
    (s : Machine) : List (Option (PeerWrite layout ordinary)) → Transcript → Machine → Prop where
  | rejected {t peers events} :
      ScheduledBody layout ordinary base (link s) s peers events t →
      t.regs.get? .PC = some (link s) → Scheduled layout ordinary base s peers (.rejected events) t
  | appended {u v t before during after pre zero post} :
      ScheduledBody layout ordinary base (link s) s before pre u →
      u.regs.get? .PC = some (target base) →
      Discv5.StoreBE.RISCV64.link u = resume base →
      ScheduledZero layout ordinary (target base) (Discv5.StoreBE.RISCV64.link u) u during zero v →
      v.regs.get? .PC = some (Discv5.StoreBE.RISCV64.link u) →
      ScheduledBody layout ordinary base (link s) v after post t →
      t.regs.get? .PC = some (link s) →
      Scheduled layout ordinary base s (before ++ during ++ after) (.appended pre zero post) t

theorem history_link {layout : TranslatedMemory} {ordinary : Address → Prop}
    (h : List (Option (PeerWrite layout ordinary))) (s : Machine) :
    link (applyHistory h s) = link s := by unfold link; rw [applyHistory_regs]

theorem history_zero_link {layout : TranslatedMemory} {ordinary : Address → Prop}
    (h : List (Option (PeerWrite layout ordinary))) (s : Machine) :
    Discv5.StoreBE.RISCV64.link (applyHistory h s) = Discv5.StoreBE.RISCV64.link s := by
  unfold Discv5.StoreBE.RISCV64.link
  rw [applyHistory_regs]

end Discv5.SendWhoareyou.RISCV64.NativeAction
