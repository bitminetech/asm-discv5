import Proofs.Discv5RequestsResendRISCV64Jumps

namespace Discv5.RequestsResend.RISCV64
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

def nodeCall (s : Machine) (base slot peer : Address) :=
  let t := advanceData s (sitePC base 26) .x10 slot
  let u := advanceData t (sitePC base 27) .x11 peer
  let v := advanceData u (sitePC base 28) .x12 32
  called v (childPC base .equalBytes) (sitePC base 29)

def nodeEvents (base : Address) : List Access :=
  [mark base 25,mark base 26,mark base 27,mark base 28]

theorem node_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 25))
    (arg_slot : s.regs.get? .x18 = some slot)
    (arg_peer : s.regs.get? .x9 = some peer)
    (aligned : Sail.BitVec.access (childPC base .equalBytes) 0 = 0#1) :
    BodyReplay base stop s (nodeEvents base) (nodeCall s base slot peer) ∧
      Kept s (nodeCall s base slot peer) := by
  let t := advanceData s (sitePC base 26) .x10 slot
  let u := advanceData t (sitePC base 27) .x11 peer
  let v := advanceData u (sitePC base 28) .x12 32
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 25] t := by
    have run := move_register (region _ (.refl s) rfl) 25 pc
      (.Regidx 18) (.Regidx 10) slot rfl arg_slot
    rw [registerStep,fallPC,pc_add _ 25 26 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x9 = some peer := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_peer
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 26] u := by
    have run := move_register (region _ kt rfl) 26 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) peer rfl h1
    rw [registerStep,fallPC,pc_add _ 26 27 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 27] v := by
    have run := add_register_immediate (region _ ku rfl) 27 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 32 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 27 28 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 28] (nodeCall s base slot peer) :=
    node_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append jump)),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def endpointCall (s : Machine) (base slot peer : Address) :=
  let t := advanceData s (sitePC base 31) .x10 (slot+72)
  let u := advanceData t (sitePC base 32) .x11 (peer+72)
  let v := advanceData u (sitePC base 33) .x12 32
  called v (childPC base .equalBytes) (sitePC base 34)

def endpointEvents (base : Address) : List Access :=
  [mark base 30,mark base 31,mark base 32,mark base 33]

theorem endpoint_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 30))
    (arg_slot : s.regs.get? .x18 = some slot)
    (arg_peer : s.regs.get? .x9 = some peer)
    (aligned : Sail.BitVec.access (childPC base .equalBytes) 0 = 0#1) :
    BodyReplay base stop s (endpointEvents base) (endpointCall s base slot peer) ∧
      Kept s (endpointCall s base slot peer) := by
  let t := advanceData s (sitePC base 31) .x10 (slot+72)
  let u := advanceData t (sitePC base 32) .x11 (peer+72)
  let v := advanceData u (sitePC base 33) .x12 32
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 30] t := by
    have run := add_register_immediate (region _ (.refl s) rfl) 30 pc
      (.Regidx 18) (.Regidx 10) 72 slot rfl arg_slot
    rw [registerStep,fallPC,pc_add _ 30 31 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x9 = some peer := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_peer
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 31] u := by
    have run := add_register_immediate (region _ kt rfl) 31 (read_put _ _ _)
      (.Regidx 9) (.Regidx 11) 72 peer rfl h1
    rw [registerStep,fallPC,pc_add _ 31 32 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 32] v := by
    have run := add_register_immediate (region _ ku rfl) 32 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 32 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 32 33 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 33] (endpointCall s base slot peer) :=
    endpoint_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append jump)),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def messageCall (s : Machine) (base work slot : Address) :=
  let t := advanceData s (sitePC base 36) .x10 work
  let u := advanceData t (sitePC base 37) .x11 slot
  called u (childPC base .message) (sitePC base 38)

def messageEvents (base : Address) : List Access :=
  [mark base 35,mark base 36,mark base 37]

theorem message_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 35))
    (arg_work : s.regs.get? .x26 = some work)
    (arg_slot : s.regs.get? .x18 = some slot)
    (aligned : Sail.BitVec.access (childPC base .message) 0 = 0#1) :
    BodyReplay base stop s (messageEvents base) (messageCall s base work slot) ∧
      Kept s (messageCall s base work slot) := by
  let t := advanceData s (sitePC base 36) .x10 work
  let u := advanceData t (sitePC base 37) .x11 slot
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 35] t := by
    have run := move_register (region _ (.refl s) rfl) 35 pc
      (.Regidx 26) (.Regidx 10) work rfl arg_work
    rw [registerStep,fallPC,pc_add _ 35 36 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x18 = some slot := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_slot
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 36] u := by
    have run := move_register (region _ kt rfl) 36 (read_put _ _ _)
      (.Regidx 18) (.Regidx 11) slot rfl h1
    rw [registerStep,fallPC,pc_add _ 36 37 _ rfl] at run
    exact run
  have jump : BodyReplay base stop u [mark base 37] (messageCall s base work slot) :=
    message_jump (fun m h hm => region m (ku.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append jump),kept_put (kept_put (kept_put ku .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def sendCall (s : Machine) (base work slot : Address) :=
  let t := advanceData s (sitePC base 39) .x10 work
  let u := advanceData t (sitePC base 40) .x11 slot
  let v := advanceData u (sitePC base 41) .x12 (slot+72)
  called v (childPC base .send) (sitePC base 42)

def sendEvents (base : Address) : List Access :=
  [mark base 38,mark base 39,mark base 40,mark base 41]

theorem send_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 38))
    (arg_work : s.regs.get? .x26 = some work)
    (arg_slot : s.regs.get? .x18 = some slot)
    (aligned : Sail.BitVec.access (childPC base .send) 0 = 0#1) :
    BodyReplay base stop s (sendEvents base) (sendCall s base work slot) ∧
      Kept s (sendCall s base work slot) := by
  let t := advanceData s (sitePC base 39) .x10 work
  let u := advanceData t (sitePC base 40) .x11 slot
  let v := advanceData u (sitePC base 41) .x12 (slot+72)
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 38] t := by
    have run := move_register (region _ (.refl s) rfl) 38 pc
      (.Regidx 26) (.Regidx 10) work rfl arg_work
    rw [registerStep,fallPC,pc_add _ 38 39 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x18 = some slot := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_slot
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 39] u := by
    have run := move_register (region _ kt rfl) 39 (read_put _ _ _)
      (.Regidx 18) (.Regidx 11) slot rfl h1
    rw [registerStep,fallPC,pc_add _ 39 40 _ rfl] at run
    exact run
  have h2 : u.regs.get? .x18 = some slot := by
    unfold u t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_slot
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 40] v := by
    have run := add_register_immediate (region _ ku rfl) 40 (read_put _ _ _)
      (.Regidx 18) (.Regidx 12) 72 slot rfl h2
    rw [registerStep,fallPC,pc_add _ 40 41 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 41] (sendCall s base work slot) :=
    send_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append jump)),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

def nonceCall (s : Machine) (base nonce slot : Address) :=
  let t := advanceData s (sitePC base 43) .x11 nonce
  let u := advanceData t (sitePC base 44) .x10 (slot+112)
  let v := advanceData u (sitePC base 45) .x12 12
  called v (childPC base .copy) (sitePC base 46)

def nonceEvents (base : Address) : List Access :=
  [mark base 42,mark base 43,mark base 44,mark base 45]

theorem nonce_call (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 42))
    (arg_nonce : s.regs.get? .x10 = some nonce)
    (arg_slot : s.regs.get? .x18 = some slot)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1) :
    BodyReplay base stop s (nonceEvents base) (nonceCall s base nonce slot) ∧
      Kept s (nonceCall s base nonce slot) := by
  let t := advanceData s (sitePC base 43) .x11 nonce
  let u := advanceData t (sitePC base 44) .x10 (slot+112)
  let v := advanceData u (sitePC base 45) .x12 12
  have kt : Kept s t := advance_kept (.refl s) _ _ _ rfl
  have r0 : BodyReplay base stop s [mark base 42] t := by
    have run := move_register (region _ (.refl s) rfl) 42 pc
      (.Regidx 10) (.Regidx 11) nonce rfl arg_nonce
    rw [registerStep,fallPC,pc_add _ 42 43 _ rfl] at run
    exact run
  have h1 : t.regs.get? .x18 = some slot := by
    unfold t
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact arg_slot
  have ku : Kept s u := advance_kept kt _ _ _ rfl
  have r1 : BodyReplay base stop t [mark base 43] u := by
    have run := add_register_immediate (region _ kt rfl) 43 (read_put _ _ _)
      (.Regidx 18) (.Regidx 10) 112 slot rfl h1
    rw [registerStep,fallPC,pc_add _ 43 44 _ rfl] at run
    exact run
  have kv : Kept s v := advance_kept ku _ _ _ rfl
  have r2 : BodyReplay base stop u [mark base 44] v := by
    have run := add_register_immediate (region _ ku rfl) 44 (read_put _ _ _)
      (.Regidx 0) (.Regidx 12) 12 0 rfl rfl
    rw [registerStep,fallPC,pc_add _ 44 45 _ rfl] at run
    exact run
  have jump : BodyReplay base stop v [mark base 45] (nonceCall s base nonce slot) :=
    nonce_jump (fun m h hm => region m (kv.trans h) hm) (read_put _ _ _) aligned
  exact ⟨r0.append (r1.append (r2.append jump)),kept_put (kept_put (kept_put kv .nextPC _ rfl) .x1 _ rfl) .PC _ rfl⟩

end Discv5.RequestsResend.RISCV64
