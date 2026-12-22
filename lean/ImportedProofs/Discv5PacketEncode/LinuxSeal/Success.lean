import ImportedProofs.Discv5PacketEncode.RISCV64CipherEnd
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Observations
import ImportedProofs.Discv5PacketEncode.LinuxSeal.Enter
import ImportedProofs.Discv5PacketEncode.LinuxSeal.AcceptedResult

namespace Discv5.PacketSeal.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity callStack outputBuffer)
open Crypto.Reference (gcmRequired)
open Crypto.Baseline (CallAccess Region)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.PacketEncode
open Discv5.PacketEncode.RISCV64 (CipherReturn)
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 28000
set_option maxHeartbeats 3800000

def serialMemory (P : Addr → Prop) : MemorySchedule P :=
  ⟨fun _ s => s.mem,fun _ _ _ _ => rfl⟩

theorem seal_success_linux {base : Addr} (call : Invocation base)
    {l : Layout} {i : Input} {a : Authdata}
    (args : SealArguments call l i a) (sizes : Buffers l i a) (payloadPresent : i.flag ≠ 1)
    {P : Addr → Prop} (held : ∀ p, call.scope.protected p → P p)
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {m : RegisterMachine}
    (seen : ∀ a, layout.observed a → P a)
    (platform : PeerPlatform layout ordinary m call.cpu)
    (view : VirtualState layout m call.cpu) (tick : Nat) :
    ∃ events, AcceptedTrace call events ∧ events.length ≤ budget call ∧
      (∀ group ∈ events, ∀ a ∈ group, ∀ e ∈ Discv5.Reseed.RISCV64.nativeObservation a,
        CallAccess call.scope (memoryEvent e)) ∧
      ∀ peers : List (Option (PeerWrite layout ordinary)), peers.length = events.length →
        ∃ out final asts, PeerLocalPath layout ordinary m peers asts final ∧
          VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
          Discv5.Reseed.RISCV64.NativeEffects m final ∧
          SamePermission call.cpu out ∧
          CipherReturn P (callStack call.cpu) (outputBuffer call.cpu call.outputExtent) call.cpu out ∧
          EncodedByteList out.mem (outputBuffer call.cpu call.outputExtent).base (cipherList i a) := by
  have room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat := by
    rw [args.input,args.capacity]
    exact sizes.gcmRoom payloadPresent
  obtain ⟨events,serial,path,result,bound,_,trace⟩ := accepted_native call room
  have ref : call.reference = (0,some (cipherList i a)) := by
    rw [Invocation.reference,args.key,args.nonce,args.input,args.aad,args.capacity,sizes.gcmCall payloadPresent]
  have status := result.status
  rw [ref] at status
  obtain ⟨shape,within,encoded⟩ := result.output (cipherList i a) (by rw [ref])
  refine ⟨events,trace,bound,path.native_observations,?_⟩
  intro peers ticks
  obtain ⟨out,final,asts,ran,related,agreement,system,frame,effects,rights⟩ :=
    native_path_in_user_mode call path held (serialMemory P) (fun _ _ _ => rfl) seen platform view
      (BorrowAgreement.refl _ _) (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) tick peers ticks
  have reg (r : Reg) : out.reg r = serial.reg r := by unfold CPU.reg; rw [agreement.registers]
  refine ⟨out,final,asts,ran,related,system,frame,effects,rights,
    ⟨agreement.pc.symm.trans result.returned,(reg _).trans result.stack,
      fun j => (reg _).trans (result.saved j),fun r h => (reg r).trans (result.platform r h),
      (reg _).trans status,?_⟩,?_⟩
  · intro p inside offStack offOutput
    refine (agreement.memory p inside).symm.trans (path.keeps_unwritable p ?_)
    apply Bool.eq_false_iff.mpr
    intro write
    exact (call.permissions.write p write).elim offStack offOutput
  · apply encoded.preserved shape within call.outputAccess.valid
    intro p present
    exact (agreement.memory p (held p (.inr (.inr present)))).symm

end Discv5.PacketSeal.RISCV64
