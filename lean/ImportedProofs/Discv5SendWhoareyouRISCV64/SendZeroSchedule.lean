import Equal.Discv5ZeroRISCV64
import ImportedProofs.Discv5ReseedRISCV64.CopySchedule

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Discv5.Baseline (Address)
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite applyHistory applyPeer applyHistory_regs)
open Discv5.StoreBE.RISCV64 (Placement pointer link patchRAM)
open Discv5.Zero.RISCV64
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

open Discv5.Baseline (Region)

theorem zero_region_byte {r : Region} (fit : r.Valid) {i : Nat} (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at fit
  change _ ≤ (r.base + BitVec.ofNat 64 i).toNat ∧
    (r.base + BitVec.ofNat 64 i).toNat < _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
  exact ⟨by omega, by omega⟩


inductive ScheduledZero (layout : TranslatedMemory) (ordinary : Address → Prop)
    (base stop : Address) :
    Machine → List (Option (PeerWrite layout ordinary)) → List Access → Machine → Prop where
  | done (m) : ScheduledZero layout ordinary base stop m [] [] m
  | next {s t u peer peers event events}
      (one : Retires base stop (applyPeer s peer) [event] t)
      (rest : ScheduledZero layout ordinary base stop t peers events u) :
      ScheduledZero layout ordinary base stop s (peer :: peers) (event :: events) u

theorem zero_path_schedule {layout : TranslatedMemory} {ordinary : Address → Prop}
    {base stop : Address} {s t : Machine} {events : List Access}
    {states : List Machine} (path : StatePath base stop s events states t)
    (coherent : ∀ h : List (Option (PeerWrite layout ordinary)),
      StatePath base stop (applyHistory h s) events (states.map (applyHistory h)) (applyHistory h t))
    (peers past : List (Option (PeerWrite layout ordinary))) (count : peers.length = events.length) :
    ScheduledZero layout ordinary base stop (applyHistory past s) peers events
      (applyHistory (peers.reverse ++ past) t) := by
  induction path generalizing peers past with
  | done =>
    cases peers with
    | nil => exact .done _
    | cons => simp at count
  | @next s middle t event events states _ _ ih =>
    cases peers with
    | nil => simp at count
    | cons peer peers =>
      have split h := coherent h
      simp only [List.map_cons] at split
      have tail (h : List (Option (PeerWrite layout ordinary))) :
          StatePath base stop (applyHistory h middle) events (states.map (applyHistory h)) (applyHistory h t) := by
        cases split h with
        | next _ more => exact more
      have after := ih tail peers (peer :: past) (by simpa using count)
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      cases split (peer :: past) with
      | next one _ => exact .next one after

private theorem zero_plan {p : Placement} {ram : Address → Prop} {base : Address}
    {s : Machine} (entry : Entry p ram base s) :
    ∃ t, StatePath base (link s) s (publicTrace base (pointer s) (count s).toNat)
      (plan p base (link s) (pointer s) (count s).toNat s) t ∧
      t.regs.get? .PC = some (link s) := by
  have frame : LoadedFrame p ram base s s := ⟨.refl s, .refl ram s, entry.loaded⟩
  have span : Span (output s) (pointer s) (count s).toNat :=
    fun _ hi => zero_region_byte entry.outputValid hi
  have n : s.regs.get? .x11 = some (BitVec.ofNat 64 (count s).toNat) := by simpa using entry.len
  obtain ⟨t, path, _, _, _, returned, _⟩ :=
    fill_call entry frame (pointer s) (count s).toNat (count s).isLt entry.starts entry.ptr n span
  exact ⟨t, path, returned⟩

theorem zero_plan_history {p : Placement} {ram : Address → Prop} {base : Address}
    {s : Machine} {layout : TranslatedMemory} {ordinary : Address → Prop}
    (entry : Entry p ram base s)
    (loan : ∀ peer : PeerWrite layout ordinary, PeerAddress p ram base s peer.physical)
    (h : List (Option (PeerWrite layout ordinary))) :
    Entry p ram base (applyHistory h s) ∧
    plan p base (link s) (pointer s) (count s).toNat (applyHistory h s) =
      (plan p base (link s) (pointer s) (count s).toNat s).map (applyHistory h) := by
  induction h with
  | nil => exact ⟨entry, (List.map_id _).symm⟩
  | cons peer past ih =>
    rcases ih with ⟨current, states⟩
    cases peer with
    | none => exact ⟨current, states⟩
    | some peer =>
      have allowed := loan peer
      have unchanged : output (applyHistory past s) = output s := by
        unfold output pointer count
        rw [applyHistory_regs]
      have access : PeerAddress p ram base (applyHistory past s) peer.physical :=
        ⟨allowed.1, allowed.2.1, by rw [unchanged]; exact allowed.2.2⟩
      refine ⟨entry_patch current peer.byte access, ?_⟩
      simp only [applyHistory, applyPeer]
      rw [plan_patch p base (link s) (pointer s) peer.physical (count s).toNat _ peer.byte
        (fun _ hi => allowed.2.2 _ (zero_region_byte entry.outputValid hi)),
        states, List.map_map]
      rfl

theorem schedule_zero {p : Placement} {ram : Address → Prop} {base : Address}
    {s t : Machine} {events : List Access} {layout : TranslatedMemory} {ordinary : Address → Prop}
    (entry : Entry p ram base s) (run : Completed base s t events)
    (loan : ∀ peer : PeerWrite layout ordinary, PeerAddress p ram base s peer.physical)
    (peers past : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ScheduledZero layout ordinary base (link s) (applyHistory past s) peers events
      (applyHistory (peers.reverse ++ past) t) := by
  obtain ⟨out, path, ret⟩ := zero_plan entry
  obtain ⟨rfl, rfl⟩ := run.1.unique path.erase run.2 ret
  apply zero_path_schedule path _ peers past ticks
  intro h
  obtain ⟨current, planEq⟩ := zero_plan_history entry loan h
  obtain ⟨final, shifted, _⟩ := zero_plan current
  have addr : pointer (applyHistory h s) = pointer s := by unfold pointer; rw [applyHistory_regs]
  have size : count (applyHistory h s) = count s := by unfold count; rw [applyHistory_regs]
  have ra : link (applyHistory h s) = link s := by unfold link; rw [applyHistory_regs]
  rw [addr, size, ra, planEq] at shifted
  have same := shifted.last
  rw [List.getLastD_map, path.last] at same
  exact same.symm ▸ shifted

end Discv5.SendWhoareyou.RISCV64
