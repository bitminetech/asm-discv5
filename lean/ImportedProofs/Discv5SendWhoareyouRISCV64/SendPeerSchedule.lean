import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPeerSites
import ImportedProofs.Discv5ReseedRISCV64.CopySchedule

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Discv5.Reseed.RISCV64 (PeerWrite TranslatedMemory applyPeer applyHistory)
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement Access view)
open Discv5.RISCV64.LinuxRAM
open Discv5.SendPacket.RISCV64
open Discv5.StoreBE.RISCV64 (patchRAM)

set_option maxRecDepth 12000

structure QueuePeerLoan (p : Placement) (initial : Machine) (base : Address)
    (layout : TranslatedMemory) (ordinary : Address → Prop) : Prop where
  normal : ∀ peer : PeerWrite layout ordinary, p.ordinary peer.physical
  outside : ∀ peer : PeerWrite layout ordinary, ∀ a, Protected p initial base a →
    p.physical a ≠ peer.physical

theorem queue_site_grant_patch {p : Placement} {initial s : Machine} {base phys : Address}
    {site : Site} (grant : QueueSiteGrant p initial s base site) (byte : BitVec 8) :
    QueueSiteGrant p initial (patchRAM s phys byte) base site := by
  refine ⟨?_, ?_, grant.jump, grant.branch⟩
  · intro imm src dst eq
    obtain ⟨origin, reg, rest⟩ := grant.load imm src dst eq
    exact ⟨origin, (Discv5.SetEndpoint.RISCV64.decodeGPR_patch s src phys byte).trans reg, rest⟩
  · intro imm src dst eq
    obtain ⟨origin, value, read, written, rest⟩ := grant.store imm src dst eq
    exact ⟨origin, value, (Discv5.SetEndpoint.RISCV64.decodeGPR_patch s src phys byte).trans read,
      (Discv5.SetEndpoint.RISCV64.decodeGPR_patch s dst phys byte).trans written, rest⟩

structure QueueRetirement (p : Placement) (initial s t : Machine) (base stop : Address)
    (site : Site) : Prop where
  stable : Stable p initial s
  loaded : Loaded (view p s) base
  inside : site ∈ sites
  pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset)
  first : base + BitVec.ofNat 64 site.offset ≠ stop
  grant : QueueSiteGrant p initial s base site
  fetch : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s
  decode : site.encoding.decode.run s = .ok site.instr s
  retire : (retireDecoded site.encoding.width site.instr).run s = .ok true t

theorem QueueRetirement.patch {p : Placement} {initial s t : Machine} {base stop : Address}
    {site : Site} {actual : Nat} {layout : TranslatedMemory} {ordinary : Address → Prop}
    (entry : Entry p actual initial base) (loan : QueuePeerLoan p initial base layout ordinary)
    (retired : QueueRetirement p initial s t base stop site) (peer : Option (PeerWrite layout ordinary)) :
    QueueRetirement p initial (applyPeer s peer) (applyPeer t peer) base stop site := by
  cases peer with
  | none => exact retired
  | some peer =>
    have apart := loan.outside peer
    have allowed := loan.normal peer
    obtain ⟨fetched, decoded, ran⟩ := queue_body_retire_peer entry retired.stable retired.loaded
      retired.inside retired.pc retired.grant retired.retire allowed apart peer.byte
    exact ⟨queue_patch_stable retired.stable allowed peer.byte,
      queue_fetch_loaded_peer entry.callerValid retired.loaded
        (fun a h => apart a (.inl (.inl h))) peer.byte,
      retired.inside, retired.pc, retired.first, queue_site_grant_patch retired.grant peer.byte,
      fetched, decoded, ran⟩

theorem QueueRetirement.history {p : Placement} {initial s t : Machine} {base stop : Address}
    {site : Site} {actual : Nat} {layout : TranslatedMemory} {ordinary : Address → Prop}
    (entry : Entry p actual initial base) (loan : QueuePeerLoan p initial base layout ordinary)
    (retired : QueueRetirement p initial s t base stop site) (past : List (Option (PeerWrite layout ordinary))) :
    QueueRetirement p initial (applyHistory past s) (applyHistory past t) base stop site := by
  induction past with
  | nil => exact retired
  | cons peer _ ih => exact ih.patch entry loan peer

theorem queue_observed_history {layout : TranslatedMemory} {ordinary : Address → Prop}
    (past : List (Option (PeerWrite layout ordinary))) (s : Machine) (pc : Address) (site : Site) :
    observed (applyHistory past s) pc site = observed s pc site := by
  induction past with
  | nil => rfl
  | cons peer rest ih => cases peer with
    | none => exact ih
    | some peer => exact (observed_patch peer.byte).trans ih

inductive CertifiedQueueBody (p : Placement) (initial : Machine) (base stop : Address) :
    Machine → List Access → Machine → Prop where
  | nil (s : Machine) : CertifiedQueueBody p initial base stop s [] s
  | next {s t u : Machine} {events : List Access} (site : Site)
      (op : QueueRetirement p initial s t base stop site)
      (rest : CertifiedQueueBody p initial base stop t events u) :
    CertifiedQueueBody p initial base stop s
      (observed s (base + BitVec.ofNat 64 site.offset) site :: events) u

inductive ScheduledQueueBody (layout : TranslatedMemory) (ordinary : Address → Prop) (base stop : Address) :
    Machine → List (Option (PeerWrite layout ordinary)) → List Access → Machine → Prop where
  | nil (s : Machine) : ScheduledQueueBody layout ordinary base stop s [] [] s
  | cons {s t u : Machine} {event : Access} {events : List Access} {peer peers}
      (op : BodyReplay base stop (applyPeer s peer) [event] t)
      (rest : ScheduledQueueBody layout ordinary base stop t peers events u) :
    ScheduledQueueBody layout ordinary base stop s (peer :: peers) (event :: events) u

theorem CertifiedQueueBody.schedule {p : Placement} {initial s t : Machine} {base stop : Address} {actual : Nat}
    {events : List Access} {layout : TranslatedMemory} {ordinary : Address → Prop}
    (path : CertifiedQueueBody p initial base stop s events t)
    (entry : Entry p actual initial base) (loan : QueuePeerLoan p initial base layout ordinary)
    (peers past : List (Option (PeerWrite layout ordinary))) (count : peers.length = events.length) :
    ScheduledQueueBody layout ordinary base stop (applyHistory past s) peers events
      (applyHistory (peers.reverse ++ past) t) := by
  induction path generalizing peers past with
  | nil =>
    cases peers with
    | nil => exact .nil _
    | cons => simp at count
  | @next s t u events site op rest ih =>
    cases peers with
    | nil => simp at count
    | cons peer peers =>
      have one := op.history entry loan (peer :: past)
      have trace := BodyReplay.next site one.inside one.pc one.first one.fetch one.decode one.retire (.done _)
      rw [queue_observed_history (peer :: past)] at trace
      have len : peers.length = events.length := by simpa using count
      have tail := ih peers (peer :: past) len
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact .cons trace tail

end Discv5.SendWhoareyou.RISCV64
