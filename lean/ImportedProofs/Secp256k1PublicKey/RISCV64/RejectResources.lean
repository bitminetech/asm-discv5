import ImportedProofs.Secp256k1PublicKey.RISCV64.EntryValues
import ImportedProofs.Secp256k1PublicKey.RISCV64.FrontAuthority
import ImportedProofs.Secp256k1PublicKey.RISCV64.ExitAuthority
import ImportedProofs.Secp256k1PublicKey.RISCV64.SuccessResources
import ImportedProofs.Secp256k1PublicKey.RISCV64.PeerRejection

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrFromDigest (digestWords)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure RejectionResources (base : Addr) (s : CPU) : Prop where
  entry : EntryValues base s
  text : TextAdmission base s
  front : DispatchAccess base s
  restore : ∀ i < 13, (Access.read (s.reg 2 - 400#64 + BitVec.ofNat 64 (288 + 8 * i)) .double).permitted s.mem = true

theorem RejectionResources.certified {base : Addr} {s : CPU} (h : RejectionResources base s)
    (invalid : ¬ validScalar (digestWords s.mem (s.reg 10)).value) :
    WrapperCertified base s rejectionOps := by
  have front := h.front.dispatch h.text h.entry.pc
  have dispatch := h.entry.dispatch
  apply front.append
  apply close_certified (h.text.after front)
  · rw [execute_dispatch, dispatch.pc, if_neg invalid]
  · intro i fit
    have permitted := allowed_after_run dispatchOps s _ (h.restore i fit)
    rw [execute_dispatch, dispatch.stack]
    rw [execute_dispatch] at permitted
    exact permitted

theorem RejectionResources.peer_execution {layout : TranslatedMemory} {ordinary : Addr → Prop} {base : Addr}
    {s : CPU} {m : RegisterMachine} (h : RejectionResources base s) (platform : PeerPlatform layout ordinary m s)
    (view : VirtualState layout m s)
    (textValid : (wrapperText base).Valid) (outside : ¬ (wrapperText base).Contains (s.reg 1))
    (invalid : ¬ validScalar (digestWords s.mem (s.reg 10)).value) (link : (s.reg 1).toNat % 2 = 0)
    (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = 145) :
    ∃ native out, WrapperPeerExecution layout ordinary m peers (wrapperTrace rejectionOps s) native ∧
      VirtualState layout native out ∧ Rejected s out ∧ SystemRegistersAgree m native ∧
      RAMFrame ordinary m native ∧ (∀ e ∈ wrapperTrace rejectionOps s, e.1 ≠ s.reg 1) := by
  have rights : SamePermission s s := fun _ => rfl
  have stable : SystemRegistersAgree m m := fun _ _ => rfl
  have ready := h.certified invalid
  obtain ⟨native, ran, projected, system, frame, _⟩ := wrapper_peer_execution platform view ready
    stable rights (RAMFrame.refl _ _) peers (ticks.trans rejection_code.2.2.2.symm)
  rw [rejection_execution] at projected
  exact ⟨native, _, ran, projected, (rejected_effect h.entry.dispatch invalid link).2,
    system, frame, ready.first_return textValid outside⟩

open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Secp256k1PointDouble.RISCV64 (restore restoreOne returnTail)

def restoreGroups (sp : Addr) : List (List Access) :=
  (frameSlots.map fun slot => [Access.read (sp + BitVec.ofNat 64 (288 + 8 * slot.index)) .double]) ++ [[], []]

theorem close_trace (s : CPU) : dataTrace (closeFrame.map Op.core) s = restoreGroups (s.reg 2) := by
  have run (slots : List FrameSlot) (t : CPU) (inc : ∀ slot ∈ slots, slot ∈ frameSlots) :
      dataTrace (((slots.map restoreOne) ++ returnTail).map Op.core) t =
        (slots.map fun slot => [Access.read (t.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) .double]) ++ [[], []] := by
    induction slots generalizing t with
    | nil => rfl
    | cons slot tail ih =>
      have held : ∀ sl ∈ frameSlots, sl.register ≠ (2 : Crypto.RISCV64.Reg) := by decide +kernel
      have ptr : ((restoreOne slot).step t).reg 2 = t.reg 2 := by
        change ((t.advance 2).put slot.register _).reg 2 = _
        rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2 : Crypto.RISCV64.Reg) ≠ 0),
          if_neg (Ne.symm (held slot (inc slot List.mem_cons_self)))]
        rfl
      change [Access.read (t.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) .double] ::
        dataTrace (((tail.map restoreOne) ++ returnTail).map Op.core) ((restoreOne slot).step t) = _
      rw [ih _ (fun x hit => inc x (List.mem_cons_of_mem _ hit)), ptr]
      rfl
  exact run frameSlots s (fun _ h => h)

theorem wrapperTrace_append (a b : List Op) (s : CPU) :
    wrapperTrace (a ++ b) s = wrapperTrace a s ++ wrapperTrace b (executeWrapper a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih =>
    change _ :: wrapperTrace (rest ++ b) (op.step s) = _ :: (wrapperTrace rest (op.step s) ++
      wrapperTrace b (executeWrapper rest (op.step s)))
    rw [ih]

theorem RejectionResources.same_trace {base : Addr} {s t : CPU}
    (a : RejectionResources base s) (b : RejectionResources base t)
    (sp : s.reg 2 = t.reg 2) (key : s.reg 10 = t.reg 10)
    (rejectS : ¬ validScalar (digestWords s.mem (s.reg 10)).value)
    (rejectT : ¬ validScalar (digestWords t.mem (t.reg 10)).value) :
    wrapperTrace rejectionOps s = wrapperTrace rejectionOps t := by
  have ds := a.entry.dispatch
  have dt := b.entry.dispatch
  unfold rejectionOps
  rw [wrapperTrace_append, wrapperTrace_append]
  apply congrArg₂ List.append
  · apply linear_trace_agreement (a.entry.pc.trans b.entry.pc.symm) (by decide +kernel)
    rw [dispatch_trace a.entry.pc, dispatch_trace b.entry.pc, sp, key]
  · rw [execute_dispatch, execute_dispatch]
    refine linear_trace_agreement ?_ (by decide +kernel) ?_
    · rw [ds.pc, dt.pc, if_neg rejectS, if_neg rejectT]
    · rw [close_trace, close_trace, ds.stack, dt.stack, sp]

theorem Rejected.outside {s t : CPU} (replayed : Rejected s t)
    (extent : (savedRegion s).Valid) (p : Addr) (outside : ¬(savedRegion s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  rw [replayed.memory]
  exact saved_outside extent p outside

end Discv5.Imported.Secp256k1PublicKey.RISCV64
