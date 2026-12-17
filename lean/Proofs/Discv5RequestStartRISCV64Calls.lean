import Proofs.Discv5RequestStartRISCV64Jumps

namespace Discv5.RequestStart.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)


set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem advance_other (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (q : Register) (a : q ≠ .PC) (b : q ≠ r) (c : q ≠ .nextPC) :
    (advanceData s pc r v).regs.get? q = s.regs.get? q := by
  unfold advanceData
  rw [read_put_other _ _ _ _ a,read_put_other _ _ _ _ b,read_put_other _ _ _ _ c]

variable {p : Placement} {s : Machine} {base stop work slot peer nonce : Address}

def clearCall (s : Machine) (base slot : Address) :=
  let t := advanceData s (sitePC base 32) .x10 slot
  let u := advanceData t (sitePC base 33) .x11 152
  called u (childPC base .zero) (sitePC base 34)

def clearEvents (base : Address) : List Access :=
  [mark base 31,mark base 32,mark base 33]

theorem clear_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 31))
    (arg_slot : s.regs.get? .x21 = some slot)
    (aligned : Sail.BitVec.access (childPC base .zero) 0 = 0#1) :
    BodyReplay base stop s (clearEvents base) (clearCall s base slot) ∧
      Kept s (clearCall s base slot) := by
  let t := advanceData s (sitePC base 32) .x10 slot
  let u := advanceData t (sitePC base 33) .x11 152
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 31] t := by
    have run := move_register (region _ (.refl s) rfl) 31 pc
      (.Regidx 21) (.Regidx 10) slot rfl arg_slot
    rw [registerStep,fallPC,pc_add _ 31 32 _ rfl] at run
    exact run
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 32] u := by
    have run := add_register_immediate (region _ kt rfl) 32 (read_put _ _ _)
      (.Regidx 0) (.Regidx 11) 152 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 32 33 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 33] (clearCall s base slot) :=
    clear_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append jump),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def nodeCall (s : Machine) (base slot peer : Address) :=
  let t := advanceData s (sitePC base 35) .x10 slot
  let u := advanceData t (sitePC base 36) .x11 peer
  let v := advanceData u (sitePC base 37) .x12 104
  called v (childPC base .copy) (sitePC base 38)

def nodeEvents (base : Address) : List Access :=
  [mark base 34,mark base 35,mark base 36,mark base 37]

theorem node_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 34))
    (arg_slot : s.regs.get? .x21 = some slot)
    (arg_peer : s.regs.get? .x9 = some peer)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s (nodeEvents base) (nodeCall s base slot peer) ∧
      Kept s (nodeCall s base slot peer) := by
  let t := advanceData s (sitePC base 35) .x10 slot
  let u := advanceData t (sitePC base 36) .x11 peer
  let v := advanceData u (sitePC base 37) .x12 104
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 34] t := by
    have run := move_register (region _ (.refl s) rfl) 34 pc
      (.Regidx 21) (.Regidx 10) slot rfl arg_slot
    rw [registerStep,fallPC,pc_add _ 34 35 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x9 = some peer := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_peer
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 35] u := by
    have run := move_register (region _ kt rfl) 35 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) peer rfl h1
    rw [registerStep,fallPC,pc_add _ 35 36 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 36] v := by
    have run := add_register_immediate (region _ ku rfl) 36 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 104 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 36 37 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 37] (nodeCall s base slot peer) :=
    node_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append jump)),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def messageCall (s : Machine) (base work slot : Address) :=
  let t := advanceData s (sitePC base 58) .x10 work
  let u := advanceData t (sitePC base 59) .x11 slot
  called u (childPC base .message) (sitePC base 60)

def messageEvents (base : Address) : List Access :=
  [mark base 57,mark base 58,mark base 59]

theorem message_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 57))
    (arg_work : s.regs.get? .x26 = some work)
    (arg_slot : s.regs.get? .x21 = some slot)
    (aligned : Sail.BitVec.access (childPC base .message) 0 = 0#1) :
    BodyReplay base stop s (messageEvents base) (messageCall s base work slot) ∧
      Kept s (messageCall s base work slot) := by
  let t := advanceData s (sitePC base 58) .x10 work
  let u := advanceData t (sitePC base 59) .x11 slot
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 57] t := by
    have run := move_register (region _ (.refl s) rfl) 57 pc
      (.Regidx 26) (.Regidx 10) work rfl arg_work
    rw [registerStep,fallPC,pc_add _ 57 58 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x21 = some slot := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_slot
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 58] u := by
    have run := move_register (region _ kt rfl) 58 (read_put _ _ _)
      (.Regidx 21) (.Regidx 11) slot rfl h1
    rw [registerStep,fallPC,pc_add _ 58 59 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 59] (messageCall s base work slot) :=
    message_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append jump),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def sendCall (s : Machine) (base work slot : Address) :=
  let t := advanceData s (sitePC base 61) .x10 work
  let u := advanceData t (sitePC base 62) .x11 slot
  let v := advanceData u (sitePC base 63) .x12 (slot+72)
  called v (childPC base .send) (sitePC base 64)

def sendEvents (base : Address) : List Access :=
  [mark base 60,mark base 61,mark base 62,mark base 63]

theorem send_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 60))
    (arg_work : s.regs.get? .x26 = some work)
    (arg_slot : s.regs.get? .x21 = some slot)
    (aligned : Sail.BitVec.access (childPC base .send) 0 = 0#1) :
    BodyReplay base stop s (sendEvents base) (sendCall s base work slot) ∧
      Kept s (sendCall s base work slot) := by
  let t := advanceData s (sitePC base 61) .x10 work
  let u := advanceData t (sitePC base 62) .x11 slot
  let v := advanceData u (sitePC base 63) .x12 (slot+72)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 60] t := by
    have run := move_register (region _ (.refl s) rfl) 60 pc
      (.Regidx 26) (.Regidx 10) work rfl arg_work
    rw [registerStep,fallPC,pc_add _ 60 61 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x21 = some slot := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_slot
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 61] u := by
    have run := move_register (region _ kt rfl) 61 (read_put _ _ _)
      (.Regidx 21) (.Regidx 11) slot rfl h1
    rw [registerStep,fallPC,pc_add _ 61 62 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x21 = some slot := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_slot
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 62] v := by
    have run := add_register_immediate (region _ ku rfl) 62 (read_put _ _ _)
      (.Regidx 21) (.Regidx 12) 72 slot rfl h2
    rw [registerStep,fallPC,pc_add _ 62 63 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 63] (sendCall s base work slot) :=
    send_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append jump)),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def nonceCall (s : Machine) (base nonce slot : Address) :=
  let t := advanceData s (sitePC base 65) .x11 nonce
  let u := advanceData t (sitePC base 66) .x10 (slot+112)
  let v := advanceData u (sitePC base 67) .x12 12
  called v (childPC base .copy) (sitePC base 68)

def nonceEvents (base : Address) : List Access :=
  [mark base 64,mark base 65,mark base 66,mark base 67]

theorem nonce_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 64))
    (arg_nonce : s.regs.get? .x10 = some nonce)
    (arg_slot : s.regs.get? .x21 = some slot)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s (nonceEvents base) (nonceCall s base nonce slot) ∧
      Kept s (nonceCall s base nonce slot) := by
  let t := advanceData s (sitePC base 65) .x11 nonce
  let u := advanceData t (sitePC base 66) .x10 (slot+112)
  let v := advanceData u (sitePC base 67) .x12 12
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 64] t := by
    have run := move_register (region _ (.refl s) rfl) 64 pc
      (.Regidx 10) (.Regidx 11) nonce rfl arg_nonce
    rw [registerStep,fallPC,pc_add _ 64 65 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x21 = some slot := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_slot
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 65] u := by
    have run := add_register_immediate (region _ kt rfl) 65 (read_put _ _ _)
      (.Regidx 21) (.Regidx 10) 112 slot rfl h1
    rw [registerStep,fallPC,pc_add _ 65 66 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 66] v := by
    have run := add_register_immediate (region _ ku rfl) 66 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 12 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 66 67 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 67] (nonceCall s base nonce slot) :=
    nonce_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append jump)),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.RequestStart.RISCV64
