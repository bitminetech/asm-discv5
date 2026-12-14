import ImportedProofs.Discv5SendWhoareyouRISCV64.SendActionGrant
import ImportedProofs.Discv5SendWhoareyouRISCV64.SendZeroSchedule
import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPeerCopy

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

open Discv5.SendPacket.RISCV64 (SafeWordEvents)

inductive ScheduledBody (layout : TranslatedMemory) (ordinary : Address → Prop) (base stop : Address) :
    Machine → List (Option (PeerWrite layout ordinary)) → List Access → Machine → Prop where
  | done (s) : ScheduledBody layout ordinary base stop s [] [] s
  | next {s t u peer peers event events}
      (one : Replay base stop (applyPeer s peer) [event] t)
      (rest : ScheduledBody layout ordinary base stop t peers events u) :
      ScheduledBody layout ordinary base stop s (peer :: peers) (event :: events) u

theorem observe_history {layout : TranslatedMemory} {ordinary : Address → Prop}
    (past : List (Option (PeerWrite layout ordinary))) (s : Machine) (pc : Address) (site : Site) :
    observed (applyHistory past s) pc site = observed s pc site := by
  have same (r : regidx) : datum (applyHistory past s) r = datum s r := by
    unfold datum
    split <;> first | rfl | rw [applyHistory_regs]
  unfold observed effectiveAddress
  split <;> first | rfl | rw [same]

theorem step_history {p : Placement} {initial s t : Machine} {actual : Nat}
    {layout : TranslatedMemory} {ordinary : Address → Prop} {root : Address} {site : Site}
    (entry : Discv5.SendPacket.RISCV64.Entry p actual initial root)
    (loan : QueuePeerLoan p initial root layout ordinary)
    (state : QueueState p initial s) (inside : site ∈ sites)
    (pc : s.regs.get? .PC = some (actionPC root + BitVec.ofNat 64 site.offset))
    (grant : QueueSiteGrant p initial s (actionPC root) site)
    (retire : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (past : List (Option (PeerWrite layout ordinary))) :
    let u := applyHistory past s
    Discv5.SendPacket.RISCV64.Stable p initial u ∧ Loaded p u (actionPC root) ∧
    QueueSiteGrant p initial u (actionPC root) site ∧
    (retireDecoded site.encoding.width site.instr).run u = .ok true (applyHistory past t) := by
  induction past with
  | nil => exact ⟨state.frame.stable, loaded_from_queue entry state.frame, grant, retire⟩
  | cons peer prior ih =>
    cases peer with
    | none => exact ih
    | some peer =>
      obtain ⟨stable, loaded, rights, ran⟩ := ih
      have here : (applyHistory prior s).regs.get? .PC =
          some (actionPC root + BitVec.ofNat 64 site.offset) := by rw [applyHistory_regs]; exact pc
      have apart := loan.outside peer
      exact ⟨queue_patch_stable stable (loan.normal peer) peer.byte,
        loaded_after_peer entry.actionValid loaded (fun a h => apart a (.inl (.inr (.inl (.inl h))))) peer.byte,
        queue_site_grant_patch rights peer.byte,
        retire_peer entry stable inside here rights ran (loan.normal peer) apart peer.byte⟩

theorem schedule_replay {p : Placement} {initial s t : Machine} {actual : Nat}
    {layout : TranslatedMemory} {ordinary : Address → Prop}
    {root stop : Address} {events : List Access}
    (entry : Discv5.SendPacket.RISCV64.Entry p actual initial root)
    (loan : QueuePeerLoan p initial root layout ordinary)
    (state : QueueState p initial s)
    (path : Replay (actionPC root) stop s events t)
    (safe : SafeWordEvents p initial root events)
    (aligned : ∀ e ∈ events, WordEventAligned e)
    (peers past : List (Option (PeerWrite layout ordinary))) (count : peers.length = events.length) :
    ScheduledBody layout ordinary (actionPC root) stop (applyHistory past s) peers events
      (applyHistory (peers.reverse ++ past) t) ∧ QueueState p initial t := by
  induction path generalizing peers past with
  | done =>
    cases peers with
    | nil => exact ⟨.done _, state⟩
    | cons => simp at count
  | @next s t u tail site member pc inside fetched decoded retired rest ih =>
    cases peers with
    | nil => simp at count
    | cons peer peers =>
      have grant := action_grant entry state member (by
        intro e h
        obtain rfl := List.mem_singleton.mp h
        exact safe _ (List.mem_cons_self ..)) (aligned _ (List.mem_cons_self ..))
      have next := step_state entry state member pc grant retired
      obtain ⟨more, result⟩ := ih next
        (fun e h => safe e (List.mem_cons_of_mem _ h))
        (fun e h => aligned e (List.mem_cons_of_mem _ h)) peers (peer :: past) (by simpa using count)
      obtain ⟨stable, loaded, _, ran⟩ := step_history entry loan state member pc grant retired (peer :: past)
      have here : (applyHistory (peer :: past) s).regs.get? .PC =
          some (actionPC root + BitVec.ofNat 64 site.offset) := by rw [applyHistory_regs]; exact pc
      have fetch := fetch_action entry rfl stable loaded member here
      obtain ⟨zca, elp⟩ := entry.platform.profile _ stable.1
      have one := Replay.next site member here inside fetch (Discv5.Action.RISCV64.decoded _ zca elp member)
        ran (.done _)
      rw [observe_history] at one
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ⟨.next one more, result⟩

end Discv5.SendWhoareyou.RISCV64.NativeAction
