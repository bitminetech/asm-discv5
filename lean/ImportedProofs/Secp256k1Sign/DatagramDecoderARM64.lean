import ImportedProofs.Secp256k1Sign.DatagramDecoder
import ImportedProofs.Secp256k1Sign.DatagramPayloadARM64
import Equal.Discv5PacketDecodeARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region CallAccess)
open Discv5.PacketDecode.ARM64

set_option maxRecDepth 55000
set_option maxHeartbeats 5400000

structure Decoder where
  copy : Word
  ctr : Word
  loadBE : Word
  calls : CallWords

structure DecodeEntry (g : Decoder) (c : DecodeSite) (i : Input) (s : State) : Prop where
  entry : Entry c.pc g.copy g.ctr g.loadBE g.calls s i.inbound i.node
  copyPlaced : (⟨g.copy,48⟩ : Region).Disjoint (imageRegion c.pc)
  loadPlaced : (⟨g.loadBE,32⟩ : Region).Disjoint (imageRegion c.pc)
  stack : s.sp = c.stack
  packet : s.readReg64 .x0 = c.packet
  node : s.readReg64 .x1 = c.node
  header : s.readReg64 .x2 = c.header
  back : s.readReg64 .lr = c.back

variable {g : Decoder} {c : DecodeSite} {i : Input} {s t : State}

def DecodeEntry.call (a : DecodeEntry g c i s) : Invocation :=
  ⟨c.pc,g.copy,g.ctr,g.loadBE,g.calls,s,i.inbound,i.node,a.entry,a.copyPlaced,a.loadPlaced⟩

structure Decoded (a : DecodeEntry g c i s) (env : a.call.Environment) (tick : Nat)
    (xs : List InstructionObservation) (out : State) : Prop where
  ran : a.call.Scheduled env tick xs out
  bounded : xs.length ≤ decodeBudget i.inbound
  result : ScheduledResult s out (PacketDecode.reference i.node i.packet)
  safe : ∀ e ∈ xs, CallAccess a.call.scope (observedAccessEvent e)
  kept : ∀ p, a.call.scope.protected p → ¬a.call.scope.exclusive p → out.mem.cells p = s.mem.cells p

theorem DecodeEntry.pair (a : DecodeEntry g c i s) (b : DecodeEntry g c i t)
    (left : a.call.Environment) (right : b.call.Environment) (tick other : Nat) :
    ∃ x y xs, Decoded a left tick xs x ∧ Decoded b right other xs y := by
  obtain ⟨x,xs,run,lim,res,ok,keep,obs⟩ := a.entry.scheduled a.copyPlaced a.loadPlaced left tick
  obtain ⟨y,ys,path,n,ret,safe,frame,trace⟩ := b.entry.scheduled b.copyPlaced b.loadPlaced right other
  have same : SameInput s t := ⟨a.stack.trans b.stack.symm,a.packet.trans b.packet.symm,
    a.node.trans b.node.symm,a.header.trans b.header.symm,a.back.trans b.back.symm⟩
  have pub : SameInput (projected c.pc g.copy g.ctr g.loadBE s i.inbound.size)
      (projected c.pc g.copy g.ctr g.loadBE t i.inbound.size) := by
    cases s; cases t
    exact ⟨same.stack,same.packet,same.nodeId,same.header,same.continuation⟩
  have sameTrace := obs.public trace pub
  subst ys
  exact ⟨x,y,xs,⟨run,lim,res,ok,keep⟩,⟨path,n,ret,safe,frame⟩⟩

theorem Decoded.returned {a : DecodeEntry g c i s} {env tick xs}
    (run : Decoded a env tick xs t) :
    t.pc = c.back ∧ t.sp = c.stack ∧ t.status = .Running ∧
    t.readReg64 .x0 = status i ∧ t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    Flag c i t.mem := by
  have h := run.result
  refine ⟨h.returnPC.trans a.back,h.stack.trans a.stack,h.live,h.result.trans (decode_status i),
    h.calleeSaved ⟨11,by decide⟩,?_⟩
  intro d someD
  have val := (h.encoded _ ((delivery i d).mp someD).1).flag
  rwa [a.header] at val

end Discv5.OnDatagram.ARM64
