import ImportedProofs.Secp256k1Sign.DatagramEmptyStartX86_64

namespace Discv5.OnDatagram.X86_64.Example

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (CtrRoutine literals)
open Crypto.Baseline (Region Authority)
open Discv5.Baseline (Address)

set_option maxHeartbeats 6200000
set_option maxRecDepth 56000

attribute [local irreducible] Mem.readSize Mem.writeSize normalized

variable {s t u : Cpu} {xs ys : List Observation}

open Crypto.X86_64 (byteView_write64)

theorem payload (r : Resident s.mem) (pc : s.rip = cpu.rip+61) (live : s.ms = none)
    (forward : s.flags.df = false) (stack : s.regs.rsp - 8 = 0xe0008)
    (ctx : s.regs.get .r15 = buffers.scratch) (ev : s.regs.get .rbx = buffers.event)
    (data : Encoded buffers input (byteView s.mem).read8) :
    Resident (toPayload .linuxNode s).mem ∧ Entry grants (toPayload .linuxNode s) := by
  obtain ⟨ip,ok,df,sp,_,_,_,mem,dst,src,len⟩ := packet_effect s live
  rw [pc,BitVec.add_assoc] at ip
  have call : toPayload .linuxNode s = enter .linuxNode .copyPacket cpu.rip (execute packetArgs s) :=
    call_effect .linuxNode .copyPacket cpu.rip _ ok ip start.packet
  have eq : byteView (execute packetArgs s).mem = packetMemory (byteView s.mem) buffers := by
    rw [mem,ctx,ev,byteView_write64,byteView_write64,byteView_write64,byteView_read64]
    simp only [packetMemory,writePrefix,BitVec.add_assoc]
    rfl
  have count : ((execute packetArgs s).regs.get .rdx).toNat = input.packet.size := by
    rw [len,byteView_read64,eq,ev]
    exact (staged data space.count valid).2
  have words : Resident (execute packetArgs s).mem := by
    rw [mem,ctx]
    exact ((r.store (p := buffers.scratch+8096) (by decide +kernel) _).store
      (p := buffers.scratch+8080) (by decide +kernel) _).store
      (p := buffers.scratch+8088) (by decide +kernel) _
  have top : (execute packetArgs s).regs.get .rsp - 8 = 0xe0008 :=
    (congrArg (· - 8) sp).trans stack
  rw [call]
  have moved : Resident (enter .linuxNode .copyPacket cpu.rip (execute packetArgs s)).mem :=
    words.store (p := (execute packetArgs s).regs.get .rsp-8) (by rw [top];decide) _
  refine ⟨moved,moved.entry (by rfl) ok (df.trans forward) top ?_ ?_ ?_⟩
  · have link : Copy.X86_64.continuation
        (enter .linuxNode .copyPacket cpu.rip (execute packetArgs s)) = cpu.rip+109 :=
      Crypto.X86_64.read64_write64 _ _ _
    rw [link];decide +kernel
  · change ((execute packetArgs s).regs.get .rdi).toNat +
      ((execute packetArgs s).regs.get .rdx).toNat ≤ _
    rw [count,dst,ctx];decide +kernel
  · change 0x90000 ≤ ((execute packetArgs s).regs.get .rsi).toNat ∧
      ((execute packetArgs s).regs.get .rsi).toNat +
        ((execute packetArgs s).regs.get .rdx).toNat < _
    rw [count,src,ev];decide +kernel

end Discv5.OnDatagram.X86_64.Example
