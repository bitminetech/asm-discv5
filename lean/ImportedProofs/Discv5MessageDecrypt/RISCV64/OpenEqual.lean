import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenObservations
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenPlatform
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenPublicExecution
import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenBudget

namespace Discv5.MessageDecrypt.RISCV64.Open

open LeanRV64D
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Addr Reg Access CPU BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (RegisterMachine SystemRegistersAgree)
open Crypto.AES128GCMAD.RISCV64 (outputBuffer callStack)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Reference (ByteList)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure UserOpenResult {base : Addr} (call : Invocation base)
    (layout : TranslatedMemory) (ordinary : Addr → Prop) (start final : RegisterMachine) (out : CPU) : Prop where
  returned : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r
  view : VirtualState layout final out
  system : SystemRegistersAgree start final
  physical : RAMFrame ordinary start final
  permissions : SamePermission call.cpu out
  status : out.reg 10#5 = BitVec.ofNat 64 call.reference.1
  output : ∀ value : ByteList, call.reference.2 = some value →
    value.WellFormed ∧ value.size ≤ call.outputExtent ∧
      EncodedByteList out.mem (outputBuffer call.cpu call.outputExtent).base value
  frame : ∀ p, call.scope.protected p → ¬(callStack call.cpu).Contains p → ¬call.written.Contains p →
    out.mem.cells p = call.cpu.mem.cells p

theorem gcm_open_in_user_scope {base : Addr} (call : Invocation base)
    {P : Addr → Prop} (held : ∀ p, call.scope.protected p → P p)
    (schedule : MemorySchedule P)
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    (seen : ∀ a, layout.observed a → P a)
    (platform : PeerPlatform layout ordinary m call.cpu)
    (view : VirtualState layout m call.cpu) (tick : Nat) :
    ∃ events, InvocationTrace call events ∧ events.length ≤ budget call ∧
      (∀ group ∈ events, ∀ a ∈ group, ∀ e ∈ Discv5.Reseed.RISCV64.nativeObservation a,
        CallAccess call.scope (memoryEvent e)) ∧
      ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
        ∃ out final asts, PeerLocalPath layout ordinary m peers asts final ∧
          UserOpenResult call layout ordinary m final out ∧
          (∀ p, P p → ¬(callStack call.cpu).Contains p → ¬call.written.Contains p →
            out.mem.cells p = call.cpu.mem.cells p) := by
  obtain ⟨events, serial, path, result, observed⟩ := execute_native call
  refine ⟨events, observed, observed.bounded, path.native_observations, ?_⟩
  intro peers ticks
  obtain ⟨out, final, asts, ran, related, agreement, system, frame, rights⟩ :=
    native_path_in_user_mode call path held schedule scheduleRights seen platform view
      (BorrowAgreement.refl _ _) (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) tick peers ticks
  have reg (r : Reg) : out.reg r = serial.reg r := by unfold CPU.reg; rw [agreement.registers]
  refine ⟨out, final, asts, ran, ⟨agreement.pc.symm.trans result.returned, (reg _).trans result.stack,
    fun i => (reg _).trans (result.saved i), fun r h => (reg r).trans (path.keeps_platform r h),
    related, system, frame, rights, (reg _).trans result.status, ?_, ?_⟩, ?_⟩
  · intro value valueEq
    obtain ⟨shape, within, encoded⟩ := result.output value valueEq
    refine ⟨shape, within, encoded.preserved shape within call.outputAccess.valid ?_⟩
    intro p present
    exact (agreement.memory p (held p (.inr (.inr present)))).symm
  · intro p inside offStack offWritten
    exact (agreement.memory p (held p inside)).symm.trans (result.frame p offStack offWritten)
  · intro p inside offStack offWritten
    exact (agreement.memory p inside).symm.trans (result.frame p offStack offWritten)

theorem gcm_open_in_user_mode {base : Addr} (call : Invocation base)
    (schedule : MemorySchedule call.scope.protected)
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    (seen : ∀ a, layout.observed a → call.scope.protected a)
    (platform : PeerPlatform layout ordinary m call.cpu)
    (view : VirtualState layout m call.cpu) (tick : Nat) :
    ∃ events, InvocationTrace call events ∧ events.length ≤ budget call ∧
      (∀ group ∈ events, ∀ a ∈ group, ∀ e ∈ Discv5.Reseed.RISCV64.nativeObservation a,
        CallAccess call.scope (memoryEvent e)) ∧
      ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
        ∃ out final asts, PeerLocalPath layout ordinary m peers asts final ∧
          UserOpenResult call layout ordinary m final out := by
  obtain ⟨events, obs, bound, borrowed, run⟩ :=
    gcm_open_in_user_scope call (fun _ h => h) schedule scheduleRights seen platform view tick
  refine ⟨events, obs, bound, borrowed, ?_⟩
  intro peers ticks
  obtain ⟨out, final, asts, actual, agrees, _⟩ := run peers ticks
  exact ⟨out, final, asts, actual, agrees⟩

#print axioms gcm_open_in_user_scope
#print axioms gcm_open_in_user_mode
#print axioms invocation_trace_public
end Discv5.MessageDecrypt.RISCV64.Open
