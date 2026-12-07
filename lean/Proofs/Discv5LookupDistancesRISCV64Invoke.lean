import Proofs.Discv5LookupDistancesRISCV64Spills
import Proofs.Discv5BucketRISCV64Adjust

noncomputable section

namespace Discv5.LookupDistances.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link pointer rightPointer)
open Discv5.Bucket.RISCV64
  (Placement allocation pushState slotAddress slotPC push_sp push_pc word_regs jump_link put_replace)

def spillTrace (s : Machine) (base : Address) : Nat → List Access
  | 0 => []
  | n + 1 =>
    if h : n < 13 then
      spillTrace s base n ++ [observe (slotPC base n) (siteAt ⟨n + 1, by omega⟩) (slotAddress s n)]
    else spillTrace s base n

theorem spill_path {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (bound : n ≤ 13) :
    BodyReplay base (link s) (allocation s base) (spillTrace s base n) (pushState p s base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have fit : n < 13 := by omega
    let j : Fin 55 := ⟨n + 1, by omega⟩
    have observedAddress : effectiveAddress (pushState p s base n) (siteAt j) = slotAddress s n := by
      have scalar := (spill_opcode n fit j rfl).2.2
      unfold effectiveAddress
      rw [scalar]
      change stackPointer (pushState p s base n) + (BitVec.ofNat 12 (8 * n)).signExtend 64 = _
      have sp : stackPointer (pushState p s base n) = (stack s).base := by
        change ((pushState p s base n).regs.get? .x2).getD 0 = _
        rw [push_sp]
        rfl
      rw [sp]
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
      | _ + 13 => omega
    have next := spill_one entry n fit
    change BodyReplay base (link s) (pushState p s base n)
      [observe (slotPC base n) (siteAt j) (effectiveAddress (pushState p s base n) (siteAt j))]
      (pushState p s base (n + 1)) at next
    rw [observedAddress] at next
    simpa only [spillTrace, dif_pos fit] using (ih (by omega)).append next

def entered (p : Placement) (s : Machine) (base : Address) : Machine :=
  put (put (put (pushState p s base 13) .nextPC (target base)) .x1 (resume base)) .PC (target base)

theorem entered_frame {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Frame p s (entered p s base) :=
  (((prologue_frame entry 13 (by decide)).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl

theorem entered_pc (p : Placement) (s : Machine) (base : Address) :
    (entered p s base).regs.get? .PC = some (target base) := read_put _ _ _

theorem entered_link (p : Placement) (s : Machine) (base : Address) :
    (entered p s base).regs.get? .x1 = some (resume base) := by
  unfold entered
  rw [read_put_other _ .PC .x1 _ (by decide), read_put]

theorem entered_sp (p : Placement) (s : Machine) (base : Address) :
    (entered p s base).regs.get? .x2 = some (stack s).base := by
  unfold entered
  rw [read_put_other _ .PC .x2 _ (by decide), read_put_other _ .x1 .x2 _ (by decide),
    read_put_other _ .nextPC .x2 _ (by decide), push_sp]
  rfl

private theorem push_keeps_arg (p : Placement) (s : Machine) (base : Address)
    (n : Nat) (reg : Register) (arg : reg = .x10 ∨ reg = .x11) :
    (pushState p s base n).regs.get? reg = s.regs.get? reg := by
  have pc : reg ≠ .PC := by rcases arg with rfl | rfl <;> decide
  have next : reg ≠ .nextPC := by rcases arg with rfl | rfl <;> decide
  have sp : reg ≠ .x2 := by rcases arg with rfl | rfl <;> decide
  induction n with
  | zero =>
    unfold pushState allocation
    rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ sp, read_put_other _ _ _ _ next]
  | succ n prev =>
    unfold pushState
    rw [read_put_other _ _ _ _ pc, word_regs, read_put_other _ _ _ _ next]
    exact prev

theorem entered_arg (p : Placement) (s : Machine) (base : Address)
    (reg : Register) (arg : reg = .x10 ∨ reg = .x11) :
    (entered p s base).regs.get? reg = s.regs.get? reg := by
  have pc : reg ≠ .PC := by rcases arg with rfl | rfl <;> decide
  have next : reg ≠ .nextPC := by rcases arg with rfl | rfl <;> decide
  have ra : reg ≠ .x1 := by rcases arg with rfl | rfl <;> decide
  unfold entered
  rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ ra, read_put_other _ _ _ _ next,
    push_keeps_arg _ _ _ _ _ arg]

theorem target_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (target base).toNat = base.toNat - 10416 := BitVec.toNat_sub_of_le entry.calleeBelow

def invokeTrace (base : Address) : List Access := [observe (base + 28#64) (siteAt 14) 0]

theorem invoke {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : BodyReplay base (link s) (pushState p s base 13) (invokeTrace base) (entered p s base) := by
  let u := pushState p s base 13
  let before := put u .nextPC (resume base)
  have pc : u.regs.get? .PC = some (base + 28#64) := push_pc p s base 13
  have beforePc : before.regs.get? .PC = some (base + 28#64) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have beforeNext : before.regs.get? .nextPC = some (resume base) := read_put _ _ _
  have targetEq : base + 28#64 + (-10444 : BitVec 21).signExtend 64 = target base := by
    rw [target, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have aligned : Sail.BitVec.access (base + 28#64 + (-10444 : BitVec 21).signExtend 64) 0 = 0#1 := by
    rw [targetEq]
    apply halfword_aligned_of_toNat
    rw [target_nat entry]
    have := entry.alignment
    have := entry.calleeBelow
    omega
  have frame := prologue_frame entry 13 (by decide)
  have effect := jump_link (-10444) (base + 28#64) (resume base) beforePc beforeNext aligned
    (entry.platform.profile before (frame.put .nextPC _ rfl).stable).1
  rw [targetEq] at effect
  have sameNext : base + BitVec.ofNat 64 (siteAt 14).offset +
      BitVec.ofNat 64 (siteAt 14).encoding.width = resume base := by
    change base + 28#64 + 4#64 = base + 32#64
    rw [BitVec.add_assoc]
    rfl
  have retired := retire_at entry frame (site_mem 14) pc (by rwa [sameNext])
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  have noData : effectiveAddress u (siteAt 14) = 0 := rfl
  change BodyReplay base (link s) u
    [observe (base + 28#64) (siteAt 14) (effectiveAddress u (siteAt 14))]
    (put (put (put before .nextPC (target base)) .x1 (resume base)) .PC (target base)) at retired
  rw [noData] at retired
  simpa only [entered, invokeTrace, before, u, put_replace] using retired

end Discv5.LookupDistances.RISCV64
