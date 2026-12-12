import ImportedProofs.Discv5PacketDecode.X86_64.ScheduledMask
import ImportedProofs.Discv5PacketDecode.X86_64.CtrSchedule

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline Crypto.AES128CTR.X86_64
open Crypto.X86_64 (Environment Event ReportedAccess byteView platformState)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

structure Unmasked (p : Program) (initial out : Cpu) (packet : ByteList) (node : NodeId) (iv : Block) : Prop where
  pc : out.rip = p.wrapper + 192#64
  live : out.ms = none
  stack : out.regs.get .rsp = privateStack initial
  header : out.regs.get .r12 = initial.regs.get .rdx
  length : out.regs.r14 = BitVec.ofNat 64 packet.bytes.size
  plaintext : EncodedByteList (byteView out.mem) (privateStack initial + 520#64) (maskOutput packet.bytes node iv)

theorem Entry.mask_unmasked {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (size : WellSized packet)
    (peer : Environment (p.scope initial packet.size)) :
    ∃ (iv : Block) (child out : Cpu) (tick : Nat) (call : WrapperInvocation p.ctr)
      (inner : call.Environment) (events : List Event),
      Authdata.vectorOf 16 (packet.bytes.data.toList.take 16) = some iv ∧
      UntilCtr p a initial packet peer child tick ∧
      call.cpu = child ∧ call.authority = ctrAuthority p.ctr child a ∧
      (∀ i s, inner.memory i s = peer.memory (tick + i) s) ∧
      (∀ i s, inner.event i s = peer.event (tick + i) s) ∧
      CtrScheduledRun p.ctr call.authority inner 0 call.cpu events out ∧ events.length ≤ call.bound ∧
      (∀ e ∈ events, CallAccess (p.scope initial packet.size) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      platformState out = platformState child ∧ Unmasked p initial out packet node iv := by
  obtain ⟨iv, child, tick, decoded, setup, ready, nextPC, header, length⟩ := entry.mask_scheduled size peer
  obtain ⟨out, events, call, inner, cpu, authority, memory, event, ran, ticks, returned, platform, bytes, grants, _⟩ :=
    entry.unmask_call ready peer tick
  have pc : out.rip = p.wrapper + 192#64 := returned.returns.trans (by rw [cpu]; exact nextPC)
  have stack : out.regs.get .rsp = privateStack initial := by
    rw [returned.stack, cpu, ready.ptr.stack, privateStack]
    bv_omega
  have keepHeader : out.regs.get .r12 = call.cpu.regs.get .r12 := returned.saved ⟨2, by decide⟩
  have keepLength : out.regs.r14 = call.cpu.regs.r14 := returned.saved ⟨4, by decide⟩
  rw [cpu] at keepHeader keepLength
  rw [ready.ptr.output] at bytes
  exact ⟨iv, child, out, tick, call, inner, events, decoded, setup, cpu, authority, memory, event, ran, ticks,
    grants, platform, ⟨pc, returned.live, stack, keepHeader.trans header, keepLength.trans length, bytes⟩⟩

end Discv5.PacketDecode.X86_64
