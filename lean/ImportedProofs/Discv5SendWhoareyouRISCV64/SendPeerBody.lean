import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPeerStep

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM
open Discv5.SendPacket.RISCV64
open Discv5.Reseed.RISCV64 (Populated put_populated)
open Discv5.SetEndpoint.RISCV64 (decodeGPR assignGPR regNumber numberedReg
  assignGPR_run read_gpr_known load_word_result store_word_result)

set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

open Discv5.Bucket.RISCV64 (Access)
open Discv5.Reseed.RISCV64 (PeerWrite TranslatedMemory applyHistory)

/-- Recover a capability for each actual retirement, including the full word at
    every effective address. No per-instruction frame assumption is needed. -/
theorem certify_queue_body {p : Placement} {initial s t : Machine} {actual : Nat}
    {base stop : Address} {events : List Access}
    (entry : Entry p actual initial base) (state : QueueState p initial s)
    (path : BodyReplay base stop s events t)
    (safe : SafeWordEvents p initial base events)
    (aligned : ∀ e ∈ events, WordEventAligned e) :
    CertifiedQueueBody p initial base stop s events t ∧ QueueState p initial t := by
  induction path with
  | done => exact ⟨.nil _, state⟩
  | @next s t u tail site member pc inside fetched decoded retired rest ih =>
    have regs := queue_word_registers_from_trace member state.present
      (aligned _ (List.mem_cons_self ..))
    have grant := queue_site_grant entry member regs (by
      intro e hit
      obtain rfl := List.mem_singleton.mp hit
      exact safe _ (List.mem_cons_self ..))
    have op : QueueRetirement p initial s t base stop site :=
      ⟨state.frame.stable, caller_loaded entry state.frame, member, pc, inside,
        grant, fetched, decoded, retired⟩
    obtain ⟨more, result⟩ := ih (state.step entry op)
      (fun e hit => safe e (List.mem_cons_of_mem _ hit))
      (fun e hit => aligned e (List.mem_cons_of_mem _ hit))
    exact ⟨.next site op more, result⟩

/-- Restrict the proved SendPacket contract to any of its native wrapper
    segments. The same segment runs after arbitrary exterior writes, and its
    history is retained at the next child boundary. -/
theorem schedule_queue_segment {p : Placement} {initial s t : Machine} {actual : Nat}
    {base stop : Address} {events : List Access} {trace : Transcript}
    {layout : TranslatedMemory} {ordinary : Address → Prop}
    (entry : Entry p actual initial base) (state : QueueState p initial s)
    (shape : TraceShape p initial base trace) (permissions : TraceGrants p initial base trace)
    (path : BodyReplay base stop s events t) (part : ∀ e ∈ events, e ∈ trace.body)
    (loan : QueuePeerLoan p initial base layout ordinary)
    (peers past : List (Option (PeerWrite layout ordinary))) (count : peers.length = events.length) :
    ScheduledQueueBody layout ordinary base stop (applyHistory past s) peers events
      (applyHistory (peers.reverse ++ past) t) ∧ QueueState p initial t := by
  obtain ⟨certified, result⟩ := certify_queue_body entry state path
    (fun e hit => permissions.1 e (part e hit))
    (fun e hit => queue_body_words_aligned entry shape e (part e hit))
  exact ⟨certified.schedule entry loan peers past count, result⟩

end Discv5.SendWhoareyou.RISCV64
