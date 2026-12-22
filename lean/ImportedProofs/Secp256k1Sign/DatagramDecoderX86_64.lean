import ImportedProofs.Secp256k1Sign.DatagramDecodeBoundX86_64
import ImportedProofs.Secp256k1Sign.DatagramDecoder
import ImportedProofs.Secp256k1Sign.DatagramPayloadX86_64

namespace Discv5.OnDatagram.X86_64

open X86 (Cpu)
open Crypto.Baseline (CallAccess Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.PacketDecode.X86_64

set_option maxRecDepth 55000
set_option maxHeartbeats 5400000

structure DecodeEntry (g : Program) (c : DecodeSite) (i : Input) (s : Cpu) where
  authority : Authority
  entry : Entry g authority s i.inbound i.node
  wrapper : g.wrapper = c.pc
  stack : s.regs.rsp = c.stack
  packet : s.regs.rdi = c.packet
  node : s.regs.rsi = c.node
  header : s.regs.rdx = c.header
  back : s.mem.readSize .q s.regs.rsp = c.back

variable {g : Program} {c : DecodeSite} {i : Input} {s t : Cpu}

def DecodeEntry.call (a : DecodeEntry g c i s) : Invocation :=
  ⟨g,a.authority,s,i.inbound,i.node,a.entry⟩

structure Decoded (a : DecodeEntry g c i s) (env : a.call.Environment) (tick : Nat)
    (xs : List NativeEvent) (out : Cpu) : Prop where
  ran : a.call.Scheduled env tick xs out
  bounded : xs.length ≤ decodeBudget i.inbound
  result : DecodeResult g s out i.inbound (PacketDecode.reference i.node i.packet)

theorem DecodeEntry.pair (a : DecodeEntry g c i s) (b : DecodeEntry g c i t)
    (left : a.call.Environment) (right : b.call.Environment) (tick other : Nat) :
    ∃ x y xs, Decoded a left tick xs x ∧ Decoded b right other xs y := by
  have same : SameInput s t := ⟨a.stack.trans b.stack.symm,a.packet.trans b.packet.symm,
    a.node.trans b.node.symm,a.header.trans b.header.symm,a.back.trans b.back.symm⟩
  obtain ⟨x,y,xs,run,path,res,ret,lim⟩ := a.entry.bounded_pair b.entry same left right tick other
  exact ⟨x,y,xs,⟨run,lim,res⟩,⟨path,lim,ret⟩⟩

variable {a : DecodeEntry g c i s} {env tick xs}

theorem Decoded.access (run : Decoded a env tick xs t) :
    (∀ e ∈ xs, CallAccess a.call.scope (e.accesses g)) ∧
    (∀ p, a.call.scope.protected p → ¬a.call.scope.exclusive p → t.mem.read p = s.mem.read p) := by
  have ran : NativeSchedule g a.authority env tick s xs t := run.ran
  exact ⟨ran.authorized a.entry.authorityScope,fun p held free =>
    ran.unwritten a.entry.authorityScope p free (fun j cpu => env.keeps j cpu p held)⟩

theorem Decoded.returned (run : Decoded a env tick xs t) :
    t.rip = c.back ∧ t.regs.rsp = c.stack+8 ∧ t.ms = none ∧
    t.regs.rax = status i ∧ t.regs.r15 = s.regs.r15 ∧ Flag c i (byteView t.mem) := by
  have h := run.result
  refine ⟨h.pc.trans a.back,h.stack.trans (congrArg (· + 8) a.stack),h.live,
    h.status.trans (decode_status i),h.r15,?_⟩
  intro d someD
  have val := (h.encoding _ ((delivery i d).mp someD).1).flag
  rwa [a.header,byteView_read64] at val

end Discv5.OnDatagram.X86_64
