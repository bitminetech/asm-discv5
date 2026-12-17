import ImportedProofs.Discv5Timers.RISCV64Decisions
import Proofs.Discv5TimersRISCV64Segments
import Proofs.Discv5TimersRISCV64Calls

namespace Discv5.Timers.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view Access advanceData)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

def inspectTrace (base slot now : Word) (q : Request) : List Access :=
  let first := liveSlotTrace base slot ++ vacantTrace base
  if q.marker = 0 then first else
    let second := expiryTrace base slot ++ notExpiredTrace base
    if q.deadline.toNat ≤ now.toNat then
      first ++ second ++ (seenTrace base slot ++ [mark base 26])
    else first ++ second

def inspectState (base now : Word) (q : Request) (s : Machine) :=
  let t := vacantState base (q.marker.zeroExtend 64) (liveSlotState base (q.marker.zeroExtend 64) s)
  if q.marker = 0 then t else
    let u := notExpiredState base now q.deadline (expiryState base q.deadline t)
    if q.deadline.toNat ≤ now.toNat then receivedState base q.received (seenState base (q.received.zeroExtend 64) u)
    else u

theorem inspect_run {p : Placement} {base stop : Address} {s : Machine} {slot now : Word} (q : Request)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 21))
    (ptr : s.regs.get? .x18 = some slot) (clock : s.regs.get? .x20 = some now)
    (marker : (mappedBytes (view p s) (slot+124) 1).zeroExtend 64 = q.marker.zeroExtend 64)
    (deadline : q.marker ≠ 0 → mappedBytes (view p s) (slot+128) 8 = q.deadline)
    (answer : q.expired now → (mappedBytes (view p s) (slot+137) 1).zeroExtend 64 = q.received.zeroExtend 64)
    (g0 : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (slot+124))
    (g1 : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (slot+128))
    (g2 : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (slot+137)) :
    let t := inspectState base now q s
    BodyReplay base stop s (inspectTrace base slot now q) t ∧
    Kept s t ∧ t.regs.get? .PC = some (sitePC base (if q.expired now then 27 else 30)) ∧
    t.mem = s.mem ∧ (q.expired now → t.regs.get? .x12 = some q.answered) := by
  obtain ⟨r0,k0⟩ := liveSlot_run region pc ptr g0 marker
  obtain ⟨r1,k1⟩ := vacant_run (answer := q.marker.zeroExtend 64)
    (fun t h e => region t (k0.trans h) e) (read_put _ _ _)
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have k := k0.trans k1
  let t := vacantState base (q.marker.zeroExtend 64) (liveSlotState base (q.marker.zeroExtend 64) s)
  have c : t.regs.get? .PC = some (sitePC base (vacantTarget (q.marker.zeroExtend 64))) := read_put _ _ _
  rw [vacant_case] at c
  dsimp only [inspectState,inspectTrace]
  by_cases busy : q.marker = 0
  · rw [if_pos busy] at c
    have idle : ¬ q.expired now := fun h => h.1 busy
    rw [if_pos busy,if_pos busy,if_neg idle]
    exact ⟨r0.append r1,k,c,rfl,fun h => (idle h).elim⟩
  rw [if_neg busy] at c
  rw [if_neg busy,if_neg busy]
  have p18 : t.regs.get? .x18 = some slot := by
    unfold t vacantState branchState liveSlotState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact ptr
  have p20 : t.regs.get? .x20 = some now := by
    unfold t vacantState branchState liveSlotState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact clock
  obtain ⟨r2,k2⟩ := expiry_run (s := t) (word := q.deadline)
    (fun v h e => region v (k.trans h) e) c p18 (fun v h e => g1 v (k.trans h) e) (deadline busy)
  have k' := k.trans k2
  let u := expiryState base q.deadline t
  have stamp : u.regs.get? .x20 = some now :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans p20
  obtain ⟨r3,k3⟩ := notExpired_run (s := u) (endAt := q.deadline)
    (fun v h e => region v (k'.trans h) e) (read_put _ _ _) stamp
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have ku := k'.trans k3
  let v := notExpiredState base now q.deadline u
  have cv : v.regs.get? .PC = some (sitePC base (notExpiredNext now q.deadline)) := read_put _ _ _
  rw [deadline_case] at cv
  have before := (r0.append r1).append (r2.append r3)
  by_cases due : q.deadline.toNat ≤ now.toNat
  · have active : q.expired now := ⟨busy,due⟩
    rw [if_pos due] at cv
    rw [if_pos due,if_pos due,if_pos active]
    have ptr' : v.regs.get? .x18 = some slot := by
      unfold v notExpiredState branchState u expiryState
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),
        advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      exact p18
    obtain ⟨r4,k4⟩ := seen_run (s := v) (word := q.received.zeroExtend 64)
      (fun y h e => region y (ku.trans h) e) cv ptr' (fun y h e => g2 y (ku.trans h) e) (answer active)
    have kv := ku.trans k4
    obtain ⟨r5,k5⟩ := received_run (v := q.received) (region _ kv rfl) (read_put _ _ _)
      ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    refine ⟨before.append (r4.append r5),kv.trans k5,read_put _ _ _,rfl,fun _ => ?_⟩
    rw [← answer_eq]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · have idle : ¬ q.expired now := fun h => due h.2
    rw [if_neg due] at cv
    rw [if_neg due,if_neg due,if_neg idle]
    exact ⟨before,ku,cv,rfl,fun h => (idle h).elim⟩

end Discv5.Timers.RISCV64
