import Proofs.Discv5DeriveKeysRISCV64CopyScalar
import ImportedProofs.Discv5OnHandshake.RISCV64RecordZeroSites
import ImportedProofs.Discv5OnHandshake.RISCV64RecordHeaderSites

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.Reference (ByteList)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length peerWindow_append)

set_option maxRecDepth 38000
set_option maxHeartbeats 3600000

variable {s t u v : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}
  {groups : List (List Access)} {i n : Nat} {stop base : Addr} {es : List Access}
  {peers : List (Option (PeerWrite layout ram))}

open Discv5.SendWhoareyou.RISCV64 (ScheduledZero)
open Discv5.RLPHeader.RISCV64.Scheduled (Interleaved)
open Discv5.PacketDecode.RISCV64 (LoadBEObservedPath)

theorem retired_zero {p link} {events : List Discv5.Zero.RISCV64.Access}
    (entry : Discv5.Zero.RISCV64.Entry p ram base start)
    (kept : Discv5.Zero.RISCV64.Kept start m)
    (path : ScheduledZero layout ram base link m peers events out)
    (idle : Quiet peers)
    (safe : ∀ e ∈ events, Granules (· ≠ stop) e.granules) :
    Retired stop m peers.length out := by
  induction path with
  | done => exact .nil
  | next one _ ih =>
    obtain ⟨rfl,quiet⟩ := idle.tail
    cases one with
    | next site member pc _ fetch decode step preserve rest =>
      cases rest
      have enabled := (entry.env.profile _ kept).1
      refine .cons ?_ (replay_zero_step member enabled fetch decode step)
        (ih (kept.trans preserve) quiet (fun e he => safe e (List.mem_cons_of_mem _ he)))
      exact fun bad => Granules.pc (e := site.encoding) (safe _ List.mem_cons_self)
        (Option.some.inj (pc.symm.trans bad))

theorem retired_header {p} {events : List Discv5.RLPHeader.RISCV64.Access}
    (entry : Discv5.RLPHeader.RISCV64.Entry p start base)
    (kept : Discv5.RLPHeader.RISCV64.Kept start m)
    (path : Interleaved layout ram p base m peers events out)
    (idle : Quiet peers)
    (safe : ∀ e ∈ events, Granules (· ≠ stop) e.granules) :
    Retired stop m peers.length out := by
  induction path with
  | nil => exact .nil
  | cons one _ ih =>
    obtain ⟨rfl,quiet⟩ := idle.tail
    cases one with
    | next site member pc fetch decode step preserve _ rest =>
      cases rest
      have enabled := (entry.platform.profile _ kept).1
      refine .cons ?_ (replay_header_step member enabled fetch decode step)
        (ih (kept.trans preserve) quiet (fun e he => safe e (List.mem_cons_of_mem _ he)))
      exact fun bad => Granules.pc (e := site.encoding.loadEncoding) (safe _ List.mem_cons_self)
        (Option.some.inj (pc.symm.trans bad))

theorem retired_load {plan} {events : List Discv5.LoadBE.RISCV64.Access}
    (path : LoadBEObservedPath layout ram base m peers plan events out)
    (idle : Quiet peers)
    (safe : ∀ e ∈ events, Granules (· ≠ stop) e.granules) :
    Retired stop m peers.length out := by
  induction path with
  | nil => exact .nil
  | @cons _ _ _ _ _ idx _ _ _ view pc ran _ _ _ ih =>
    obtain ⟨rfl,quiet⟩ := idle.tail
    refine .cons ?_ ran (ih quiet (fun e he => safe e (List.mem_cons_of_mem _ he)))
    have addr := view.regs.pc.trans (congrArg some pc)
    exact fun bad => Granules.pc (e := (Discv5.PacketDecode.RISCV64.loadBESitePlan idx).encoding)
      (safe _ List.mem_cons_self) (Option.some.inj (addr.symm.trans bad))

theorem retired_move {p} {events : List Discv5.Copy.RISCV64.Access}
    (entry : Discv5.Copy.RISCV64.Entry p base start)
    (kept : Discv5.Copy.RISCV64.Kept start m)
    (path : ScheduledCopyPath layout ram base m peers events out)
    (idle : Quiet peers)
    (safe : Covered (· ≠ stop) (events.flatMap nativeCopyObservation)) :
    Retired stop m peers.length out := by
  induction path with
  | nil => exact .nil
  | cons one _ ih =>
    obtain ⟨rfl,quiet⟩ := idle.tail
    cases one with
    | next site member pc fetch decode step preserve rest =>
      cases rest
      have enabled := (entry.ram.profile _ kept).1
      rw [List.flatMap_cons] at safe
      refine .cons ?_ (Discv5.DeriveKeys.RISCV64.replay_copy_step member enabled fetch decode step)
        (ih (kept.trans preserve) quiet safe.split.2)
      intro bad
      apply Granules.pc (e := site.encoding) _ (Option.some.inj (pc.symm.trans bad))
      intro g hg j hj
      exact safe.split.1.split.1.split.1 (.fetch g.1 g.2) (List.mem_map.mpr ⟨g,hg,rfl⟩) j hj

end Discv5.ENRDecode.RISCV64
