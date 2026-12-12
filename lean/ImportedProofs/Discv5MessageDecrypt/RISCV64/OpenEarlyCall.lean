import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenEarlyCompletion

namespace Discv5.MessageDecrypt.RISCV64.Open

open LeanRV64D
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Addr CPU Access Reg MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (RegisterMachine SystemRegistersAgree)
open Crypto.AES128GCMAD.RISCV64 (instructions callStack returnCode)
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity wrapperReturn)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.Keccak256 (byteLength)
open Crypto.Reference (gcmAD_short gcmAD_small)
open Crypto.HMACSHA256.RISCV64 (frameSlot within_scope)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

inductive EarlyTrace {base : Addr} (call : Invocation base) : List (List Access) → Prop
  | short (size : call.sealed.bytes.size < 16) :
      EarlyTrace call (shortEvents call.cpu ++ observations returnCode (afterTagLength call.cpu))
  | small (tag : 16 ≤ call.sealed.bytes.size)
      (capacity : (wrapperOutputCapacity call.cpu).toNat < 24 + (call.sealed.bytes.size - 16)) :
      EarlyTrace call (smallEvents call.cpu (decide ((wrapperOutputCapacity call.cpu).toNat < 24)) ++
        observations returnCode (afterGuards call.cpu))

set_option maxRecDepth 12000 in
private theorem early_serial {base : Addr} (call : Invocation base) {events : List (List Access)}
    (route : EarlyTrace call events) :
    ∃ out, OpenSerial base call.cpu events out ∧ Completion call out := by
  cases route with
  | short size =>
    obtain ⟨past, rejected⟩ := short_native call size
    have reference : call.reference = (3, none) := gcmAD_short _ _ _ _ _ size
    exact ⟨_, complete_rejection call past rejected.pc rejected.stack rejected.statusReg reference
      (fun p _ => congrArg (·.cells p) rejected.memory)⟩
  | small tag capacity =>
    obtain ⟨past, rejected⟩ := small_native call tag capacity
    have reference : call.reference = (1, none) := gcmAD_small _ _ _ _ _ tag capacity
    exact ⟨_, complete_rejection call past rejected.pc rejected.stack rejected.statusReg reference
      (fun p _ => congrArg (·.cells p) rejected.memory)⟩

theorem early_rejection_in_user_mode {base : Addr} (call : Invocation base)
    {events : List (List Access)} (route : EarlyTrace call events)
    (schedule : MemorySchedule call.scope.protected)
    (scheduleRights : ∀ n q, SamePermission q (q.write (schedule.advance n q)))
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    (platform : PeerPlatform layout ordinary m call.cpu)
    (view : VirtualState layout m call.cpu)
    (seen : ∀ p, layout.observed p → call.scope.protected p)
    (tick : Nat) (peers : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ∃ out final asts, PeerLocalPath layout ordinary m peers asts final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission call.cpu out ∧
      out.pc = call.cpu.reg 1#5 ∧ out.reg 2#5 = call.cpu.reg 2#5 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register) ∧
      out.reg 10#5 = BitVec.ofNat 64 call.reference.1 ∧
      (∀ p, call.scope.protected p → ¬(callStack call.cpu).Contains p → ¬call.written.Contains p →
        out.mem.cells p = call.cpu.mem.cells p) ∧
      (∀ group ∈ events, ∀ access ∈ group, CallAccess call.scope (memoryEvent access)) := by
  obtain ⟨serial, path, correct⟩ := early_serial call route
  have borrowed := path.borrowed_accesses call.permissions
  obtain ⟨out, final, asts, execution, output, agreement, system, frame, rights⟩ :=
    open_serial_in_user_mode path schedule scheduleRights (fun i fit => wrapper_held call i (by omega))
      (fun group h a member => within_scope (borrowed group h a member)) call.aligned call.wrapperExec seen
      platform view (BorrowAgreement.refl _ _) (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) tick peers ticks
  have reg (r : Reg) : out.reg r = serial.reg r := by unfold CPU.reg; rw [agreement.registers]
  exact ⟨out, final, asts, execution, output, system, frame, rights, agreement.pc.symm.trans correct.returned,
    (reg _).trans correct.stack, (fun i => (reg _).trans (correct.saved i)), (reg _).trans correct.status,
    (fun p owned offStack offWritten => (agreement.memory p owned).symm.trans (correct.frame p offStack offWritten)),
    borrowed⟩

#print axioms early_rejection_in_user_mode
end Discv5.MessageDecrypt.RISCV64.Open
