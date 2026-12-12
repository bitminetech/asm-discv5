import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentOpenResult

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (AES128Key ByteList)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerLocalPath PeerWrite SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem prologue_count (linked : LinkedImage) : (prologue linked).length = 20 := by cases linked <;> decide +kernel
theorem restore_count (linked : LinkedImage) : (restore linked).length = 14 := by cases linked <;> decide +kernel

def guardTicks (packet : ByteList) (header : Header) := if (sealed packet.bytes header).size < 17 then 4 else 6

theorem guard_registers (linked : LinkedImage) (s : CPU) (r : Reg) (h : r = 3#5 ∨ r = 4#5) :
    (guardChecked linked s).reg r = s.reg r := by
  rcases h with rfl | rfl <;>
    exact (guard_keeps_register _ _ (by decide) (by decide)).trans
      (setup_keeps_register _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

theorem run_gate {linked : LinkedImage} {s t g : CPU} {packet : ByteList} {header : Header}
    (gate : ParentGate linked s t g packet header)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {start : RegisterMachine}
    (platform : PeerPlatform layout ordinary start s) (view : VirtualState layout start s)
    (schedule : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    ∃ mid out,
      ScheduledLocal layout ordinary linked (wrappedAddress linked) start (peerSpan schedule tick 20)
        (prologue linked) (wrapperObservations s (prologue linked)) mid ∧
      PeerLocalPath layout ordinary mid (peerSpan schedule (tick+20) (guardTicks packet header))
        ((guardSites linked t).map Site.instr) out ∧
      VirtualState layout out g ∧ SystemRegistersAgree start out ∧ RAMFrame ordinary start out ∧ SamePermission s g := by
  obtain ⟨mid, setup, projected, system, ram⟩ := gate.first.scheduled platform view (fun _ _ => rfl)
    (fun _ => rfl) (RAMFrame.refl _ _) (peerSpan schedule tick 20)
    ((peerSpan_length _ _ _).trans (prologue_count linked).symm)
  obtain ⟨out, evaluated, verified, sys, physical, perms⟩ := gate.guard.scheduled platform projected
    system gate.first.permissions ram (peerSpan schedule (tick+20) (guardTicks packet header))
    ((peerSpan_length _ _ _).trans gate.ticks.symm)
  exact ⟨mid, out, setup, evaluated, verified, system.trans sys, ram.trans physical, perms⟩

theorem run_return {linked : LinkedImage} {s t : CPU} {packet : ByteList} {header : Header}
    {key : AES128Key} {capacity : Nat} (entry : ParentEntry linked s packet header key capacity)
    (ready : ReturnReady linked s t) {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {start m : RegisterMachine} (platform : PeerPlatform layout ordinary start s)
    (view : VirtualState layout m t) (sys : SystemRegistersAgree start m) (ram : RAMFrame ordinary start m)
    (schedule : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    ∃ (logicalMid out : CPU) (mid final : RegisterMachine),
      ScheduledLocal layout ordinary linked (wrappedAddress linked) m (peerSpan schedule tick 14)
        (restore linked) (wrapperObservations t (restore linked)) mid ∧
      ScheduledLocal layout ordinary linked (wrappedAddress linked) mid [schedule (tick+14)] [finalReturnSite linked]
        (wrapperObservations logicalMid [finalReturnSite linked]) final ∧
      VirtualState layout final out ∧ SystemRegistersAgree start final ∧ RAMFrame ordinary start final ∧
      RestoredABI s out ∧ out.reg 10#5 = t.reg 10#5 ∧ out.mem = t.mem ∧ SamePermission s out := by
  obtain ⟨u, out, model, ret, regs, status, mem⟩ := return_abi entry ready
  obtain ⟨mid, steps, projected, sys₁, ram₁⟩ := model.scheduled platform view sys ready.permission ram
    (peerSpan schedule tick 14) ((peerSpan_length _ _ _).trans (restore_count linked).symm)
  have perms : SamePermission s u := fun p => (ready.permission p).trans (model.permissions p)
  obtain ⟨final, endPath, returned, sys₂, ram₂⟩ := ret.scheduled platform projected (sys.trans sys₁)
    perms (ram.trans ram₁) [schedule (tick+14)] rfl
  exact ⟨u, out, mid, final, steps, endPath, returned, (sys.trans sys₁).trans sys₂,
    (ram.trans ram₁).trans ram₂, regs, status, mem, fun p => (perms p).trans (ret.permissions p)⟩

#print axioms run_gate
#print axioms run_return
end Discv5.MessageDecrypt.RISCV64
