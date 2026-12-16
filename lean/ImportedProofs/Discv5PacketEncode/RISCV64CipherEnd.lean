import ImportedProofs.Discv5PacketEncode.RISCV64Isolation
import ImportedProofs.Discv5PacketEncode.RISCV64Invocations

namespace Discv5.PacketEncode.RISCV64

open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (CallAccess Region)
open EthLibPacket.Networking.Discv5
open Crypto.HMACSHA256.RISCV64 (frameSlot)
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000

variable {l : Layout} {i : Input} {a : Authdata} {base : BitVec 64} {f : Discv5.PacketEncode.Frame}

/-- The caller keeps ownership of its protected cells outside the two regions
    lent for this invocation. The peer restriction is pointwise in the schedule. -/
structure CipherReturn (held : BitVec 64 → Prop) (stack output : Region)
    (s out : Crypto.RISCV64.CPU) : Prop where
  returns : out.pc = s.reg 1#5
  stackPointer : out.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  reserved : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r
  status : out.reg 10#5 = 0#64
  frame : ∀ p, held p → ¬stack.Contains p → ¬output.Contains p →
    out.mem.cells p = s.mem.cells p

section
open Crypto.AES128CTR.RISCV64

theorem mask_return (call : WrapperInvocation base) (env : wrapperSpecification.Environment call)
    (args : MaskArguments call i a) (sizes : Buffers l i a)
    (v : f.Valid) (arch : f.isa = .riscv64)
    (sp : call.cpu.reg 2#5 = f.childSP)
    (dest : call.cpu.reg 13#5 = f.masked.base)
    (extent : call.outputExtent = 520)
    (held : BitVec 64 → Prop)
    (stable : ∀ j t p, held p → (env.schedule.advance j t).cells p = t.mem.cells p) :
    ∃ (out : Crypto.RISCV64.CPU) (events : List wrapperSpecification.Event),
      wrapperSpecification.scheduled call env events out ∧ events.length ≤ wrapperSpecification.stepBound call ∧
      wrapperSpecification.result call out ∧
      (∀ event ∈ events, ∀ access ∈ wrapperSpecification.accesses event, CallAccess call.scope access) ∧
      CipherReturn held f.ctr f.masked call.cpu out ∧
      EncodedByteList out.mem f.masked.base (maskList i a) := by
  obtain ⟨out,events,run,bound,result,access,status,data⟩ :=
    mask_run call env args sizes
  have allocation := (crypto_stack v arch call.cpu sp).2.1
  have output : wrapperOutputRegion call.cpu call.outputExtent = f.masked := by
    change (⟨call.cpu.reg 13#5,call.outputExtent⟩ : Region) = _
    rw [dest,extent]
    rfl
  rw [dest] at data
  refine ⟨out,events,run,bound,result,access,⟨result.returns,result.stack,result.saved,result.platform,status,?_⟩,data⟩
  intro p hp deep other
  apply mask_frame run.1 p (fun j t => stable j t p hp)
  intro e present act member write
  have hit := (access e present _ (List.mem_map_of_mem member)).2.1 p write
  change (wrapperAllocation call.cpu).Contains p ∨ (wrapperOutputRegion call.cpu call.outputExtent).Contains p at hit
  rw [allocation,output] at hit
  exact hit.elim deep other

end

section
open Crypto.AES128GCMAE.RISCV64

theorem seal_return (call : Invocation base) (env : specification.Environment call)
    (args : SealArguments call l i a) (sizes : Buffers l i a) (payloadPresent : i.flag ≠ 1)
    (v : f.Valid) (arch : f.isa = .riscv64)
    (sp : call.cpu.reg 2#5 = f.childSP)
    (dest : call.cpu.reg 14#5 = f.ciphertext.base)
    (extent : call.outputExtent = 1304)
    (held : BitVec 64 → Prop)
    (stable : ∀ j t p, held p → (env.schedule.advance j t).cells p = t.mem.cells p) :
    ∃ (out : specification.State) (events : List specification.Event),
      specification.scheduled call env events out ∧ events.length ≤ specification.stepBound call ∧
      specification.result call out ∧
      (∀ event ∈ events, ∀ access ∈ specification.accesses event, CallAccess call.scope access) ∧
      CipherReturn held f.gcm f.ciphertext call.cpu out.2 ∧
      EncodedByteList out.2.mem f.ciphertext.base (cipherList i a) := by
  obtain ⟨out,events,run,bound,result,access,status,data⟩ :=
    seal_run call env args sizes payloadPresent
  have allocation := (crypto_stack v arch call.cpu sp).1
  have output : outputBuffer call.cpu call.outputExtent = f.ciphertext := by
    change (⟨call.cpu.reg 14#5,call.outputExtent⟩ : Region) = _
    rw [dest,extent]
    rfl
  rw [output] at data
  refine ⟨out,events,run,bound,result,access,⟨result.returned,result.stack,result.saved,result.platform,status,?_⟩,data⟩
  intro p hp deep other
  apply seal_frame run p (fun j t => stable j t p hp)
  intro e present act member write
  have hit := (access e present _ (List.mem_map_of_mem member)).2.1 p write
  change (callStack call.cpu).Contains p ∨ (outputBuffer call.cpu call.outputExtent).Contains p at hit
  rw [allocation,output] at hit
  exact hit.elim deep other

end

end Discv5.PacketEncode.RISCV64
