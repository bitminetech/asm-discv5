import ImportedProofs.Discv5PacketEncode.RISCV64Ambient
import ImportedProofs.Discv5SendMessage.RISCV64Retained
import ImportedProofs.Discv5SendMessage.RISCV64Return

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 660000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open PacketEncode.RISCV64 (fixedRegs)

theorem firstState_platform (p : Placement) (base : Address) (s : Machine) (l : Layout) :
    fixedRegs (firstState p base s l) = fixedRegs s := by
  unfold fixedRegs firstState flagged contextState
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact push_preserves p s base _ (by decide) (by decide) (by decide) 13

theorem sendIv_platform (s : Machine) (base state head : Address) :
    fixedRegs (sendIv s base state head) = fixedRegs s := by
  unfold fixedRegs sendIv called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendSource_platform (s : Machine) (base head state : Address) :
    fixedRegs (sendSource s base head state) = fixedRegs s := by
  unfold fixedRegs sendSource called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendFind_platform (s : Machine) (base work peer endpoint : Address) :
    fixedRegs (sendFind s base work peer endpoint) = fixedRegs s := by
  unfold fixedRegs sendFind called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem selectSlot_platform (base : Address) (l : Layout) (i : Input) (s : Machine) :
    fixedRegs (selectSlot base l i s) = fixedRegs s := by
  unfold fixedRegs selectSlot sessionBranch branchState saveSlot
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem updated_platform (p : Placement) (base : Address) (l : Layout) (i : Input) (j : Nat) (s : Machine) :
    fixedRegs (updated p base l i j s) = fixedRegs s := by
  unfold fixedRegs updated stampUpdate stampRaised sequenceUpdate sequenceRaised
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendCount_platform (s : Machine) (base head counter : Address) :
    fixedRegs (sendCount s base head counter) = fixedRegs s := by
  unfold fixedRegs sendCount called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendSuffix_platform (s : Machine) (base state head : Address) :
    fixedRegs (sendSuffix s base state head) = fixedRegs s := by
  unfold fixedRegs sendSuffix called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem matched_platform (base slot work : Address) (s : Machine) :
    fixedRegs (matched base slot work s) = fixedRegs s := by
  unfold fixedRegs matched branchState
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendNonce_platform (s : Machine) (base state head : Address) :
    fixedRegs (sendNonce s base state head) = fixedRegs s := by
  unfold fixedRegs sendNonce called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendKey_platform (s : Machine) (base state work : Address) :
    fixedRegs (sendKey s base state work) = fixedRegs s := by
  unfold fixedRegs sendKey called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem probeHeader_platform (p : Placement) (base work : Address) (s : Machine) :
    fixedRegs (probeHeader p base work s) = fixedRegs s := by
  unfold fixedRegs probeHeader
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem sendProbe_platform (s : Machine) (base state probePtr : Address) :
    fixedRegs (sendProbe s base state probePtr) = fixedRegs s := by
  unfold fixedRegs sendProbe called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem unmatched_platform (base work data : Address) (s : Machine) :
    fixedRegs (unmatched base work data s) = fixedRegs s := by
  unfold fixedRegs unmatched
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem encodeStart_platform (p : Placement) (base : Address) (l : Layout) (i : Input) (s : Machine) :
    fixedRegs (encodeStart p base l i s) = fixedRegs s := by
  unfold fixedRegs encodeStart sendEncode called outputHeader
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem statusBranch_platform (base status : Address) (s : Machine) :
    fixedRegs (statusBranch base status s) = fixedRegs s := by
  unfold fixedRegs statusBranch branchState
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]

theorem sendSend_platform (s : Machine) (base work endpoint : Address) :
    fixedRegs (sendSend s base work endpoint) = fixedRegs s := by
  unfold fixedRegs sendSend called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

open Discv5.PacketEncode.RISCV64 (Ambient)
open Discv5.Bucket.RISCV64 (patchWord patch_word_frame pushState slotAddress)
open Crypto.RISCV64.SailPort (IsSystemRegister)
open Discv5.Reseed.RISCV64 (put_populated)
open Discv5.NodeAdd.RISCV64 (volatile)

set_option maxHeartbeats 4200000

def OrdinarySlot (p : Placement) (a : Address) : Prop :=
  ∀ j < 8, p.ordinary (p.physical a + BitVec.ofNat 64 j)

private theorem system_nonvolatile : ∀ r : Register, IsSystemRegister r → volatile r = false := by
  intro r
  cases r <;> first | exact fun _ => rfl | decide

variable {t : Machine}

theorem extend_put {r : Register} {v : RegisterType r} (ok : volatile r = true)
    (a : Ambient p s t) : Ambient p s (put t r v) := by
  have kept (q : Register) (stable : volatile q = false) :
      (put t r v).regs.get? q = t.regs.get? q :=
    read_put_other _ _ _ _ (fun e => by subst q; simp [ok] at stable)
  refine ⟨fun q h => (kept q (system_nonvolatile q h)).trans (a.system q h),
    (kept _ rfl).trans a.gp,(kept _ rfl).trans a.tp,
    fun h => put_populated _ _ _ (a.live h),a.ram,a.tags,a.output,a.cycles,a.choice⟩

theorem extend_data {r : Register} {v : RegisterType r} {next : Address} (ok : volatile r = true)
    (a : Ambient p s t) : Ambient p s (advanceData t next r v) :=
  extend_put rfl (extend_put ok (extend_put rfl a))

theorem extend_word {address value : Address} (ram : OrdinarySlot p address)
    (a : Ambient p s t) : Ambient p s (patchWord t (p.physical address) value) :=
  ⟨a.system,a.gp,a.tp,a.live,a.ram.trans (patch_word_frame ram),a.tags,a.output,a.cycles,a.choice⟩

theorem extend_store {address value base : Address} {site : SiteIndex} (ram : OrdinarySlot p address)
    (a : Ambient p s t) : Ambient p s (storedWord p base site t address value) :=
  extend_put rfl (extend_word ram (extend_put rfl a))

theorem push_ambient {base : Address} {n : Nat}
    (ram : ∀ j < n, OrdinarySlot p (slotAddress s j)) : Ambient p s (pushState p s base n) := by
  induction n with
  | zero => exact extend_put rfl (extend_put rfl (extend_put rfl (.refl _ _)))
  | succ n ih =>
    exact extend_put rfl (extend_word (ram n (Nat.lt_succ_self _))
      (extend_put rfl (ih fun j hj => ram j (Nat.lt_succ_of_lt hj))))

structure OrdinaryStores (p : Placement) (l : Layout) (initial : Machine) : Prop where
  spill : ∀ j < 13, OrdinarySlot p (slotAddress initial j)
  flag : OrdinarySlot p (l.header.base+32)
  sequence : ∀ j < 256, OrdinarySlot p ((l.slot j).base+104)
  stamp : ∀ j < 256, OrdinarySlot p ((l.slot j).base+64)
  probe : ∀ j < 3, OrdinarySlot p (l.probeData.base+BitVec.ofNat 64 (8*j))
  output : ∀ j < 3, OrdinarySlot p (l.output.base+BitVec.ofNat 64 (8*j))

theorem firstState_ambient (p : Placement) (base : Address) (s : Machine) (l : Layout)
    (ram : OrdinaryStores p l s) :
    Ambient p s (firstState p base s l) := by
  unfold firstState flagged contextState
  exact extend_store ram.flag (extend_data rfl (extend_data rfl (
    extend_data rfl (extend_data rfl (extend_data rfl (
    push_ambient ram.spill))))))

theorem sendIv_ambient (s : Machine) (base state head : Address) :
    Ambient p s (sendIv s base state head) := by
  unfold sendIv called
  exact extend_put rfl (extend_put rfl (extend_put rfl (
    extend_data rfl (extend_data rfl (extend_data rfl (
    Ambient.refl _ _))))))

theorem sendSource_ambient (s : Machine) (base head state : Address) :
    Ambient p s (sendSource s base head state) := by
  unfold sendSource called
  exact extend_put rfl (extend_put rfl (extend_put rfl (
    extend_data rfl (extend_data rfl (extend_data rfl (
    Ambient.refl _ _))))))

theorem sendFind_ambient (s : Machine) (base work peer endpoint : Address) :
    Ambient p s (sendFind s base work peer endpoint) := by
  unfold sendFind called
  exact extend_put rfl (extend_put rfl (extend_put rfl (
    extend_data rfl (extend_data rfl (extend_data rfl (
    Ambient.refl _ _))))))

theorem selectSlot_ambient (base : Address) (l : Layout) (i : Input) (s : Machine) :
    Ambient p s (selectSlot base l i s) := by
  unfold selectSlot sessionBranch branchState saveSlot
  exact extend_put rfl (extend_put rfl (extend_data rfl (
    Ambient.refl _ _)))

theorem updated_ambient (p : Placement) (base : Address) (l : Layout) (i : Input) (j : Nat) (s : Machine)
    {initial : Machine} (ram : OrdinaryStores p l initial) (hj : j < 256) :
    Ambient p s (updated p base l i j s) := by
  unfold updated stampUpdate stampRaised sequenceUpdate sequenceRaised
  exact extend_store (ram.stamp j hj) (extend_data rfl (extend_data rfl (
    extend_store (ram.sequence j hj) (extend_data rfl (extend_data rfl (
    Ambient.refl _ _))))))

theorem sendCount_ambient (s : Machine) (base head counter : Address) :
    Ambient p s (sendCount s base head counter) := by
  unfold sendCount called
  exact extend_put rfl (extend_put rfl (extend_put rfl (
    extend_data rfl (extend_data rfl (extend_data rfl (
    Ambient.refl _ _))))))

theorem sendSuffix_ambient (s : Machine) (base state head : Address) :
    Ambient p s (sendSuffix s base state head) := by
  unfold sendSuffix called
  exact extend_put rfl (extend_put rfl (extend_put rfl (
    extend_data rfl (extend_data rfl (extend_data rfl (
    Ambient.refl _ _))))))

theorem matched_ambient (base slot work : Address) (s : Machine) :
    Ambient p s (matched base slot work s) := by
  unfold matched branchState
  exact extend_put rfl (extend_put rfl (extend_data rfl (
    extend_data rfl (extend_data rfl (extend_data rfl (
    Ambient.refl _ _))))))

theorem sendNonce_ambient (s : Machine) (base state head : Address) :
    Ambient p s (sendNonce s base state head) := by
  unfold sendNonce called
  exact extend_put rfl (extend_put rfl (extend_put rfl (
    extend_data rfl (extend_data rfl (extend_data rfl (
    Ambient.refl _ _))))))

theorem sendKey_ambient (s : Machine) (base state work : Address) :
    Ambient p s (sendKey s base state work) := by
  unfold sendKey called
  exact extend_put rfl (extend_put rfl (extend_put rfl (
    extend_data rfl (extend_data rfl (extend_data rfl (
    extend_data rfl (extend_data rfl (Ambient.refl _ _))))))))

theorem probeHeader_ambient (p : Placement) (base work : Address) (s : Machine)
    (ram : ∀ j < 3, OrdinarySlot p (work+13096+BitVec.ofNat 64 (8*j))) :
    Ambient p s (probeHeader p base work s) := by
  unfold probeHeader
  exact extend_store (ram 1 (by decide)) (extend_data rfl (extend_store (ram 0 (by decide)) (
    extend_data rfl (extend_store (ram 2 (by decide)) (extend_data rfl (
    extend_data rfl (extend_data rfl (extend_data rfl (
    Ambient.refl _ _)))))))))

theorem sendProbe_ambient (s : Machine) (base state probePtr : Address) :
    Ambient p s (sendProbe s base state probePtr) := by
  unfold sendProbe called
  exact extend_put rfl (extend_put rfl (extend_put rfl (
    extend_data rfl (extend_data rfl (extend_data rfl (
    Ambient.refl _ _))))))

theorem unmatched_ambient (base work data : Address) (s : Machine) :
    Ambient p s (unmatched base work data s) := by
  unfold unmatched
  exact extend_data rfl (extend_data rfl (extend_data rfl (
    extend_data rfl (Ambient.refl _ _))))

theorem encodeStart_ambient (p : Placement) (base : Address) (l : Layout) (i : Input) (s : Machine)
    {initial : Machine} (ram : OrdinaryStores p l initial) :
    Ambient p s (encodeStart p base l i s) := by
  unfold encodeStart sendEncode called outputHeader
  exact extend_put rfl (extend_put rfl (extend_put rfl (
    extend_data rfl (extend_data rfl (extend_data rfl (
    extend_data rfl (extend_store (ram.output 1 (by decide)) (extend_data rfl (
    extend_store (ram.output 0 (by decide)) (extend_data rfl (extend_store (ram.output 2 (by decide)) (
    extend_data rfl (extend_data rfl (extend_data rfl (
    Ambient.refl _ _)))))))))))))))

theorem statusBranch_ambient (base status : Address) (s : Machine) :
    Ambient p s (statusBranch base status s) := by
  unfold statusBranch branchState
  exact extend_put rfl (extend_put rfl (Ambient.refl _ _))

theorem sendSend_ambient (s : Machine) (base work endpoint : Address) :
    Ambient p s (sendSend s base work endpoint) := by
  unfold sendSend called
  exact extend_put rfl (extend_put rfl (extend_put rfl (
    extend_data rfl (extend_data rfl (Ambient.refl _ _)))))

end Discv5.SendMessage.RISCV64
