import ImportedProofs.Secp256k1Sign.DatagramStaging
import ImportedProofs.Secp256k1Sign.DatagramCopyRISCV64
import ImportedProofs.Secp256k1Sign.DatagramNormalizeRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open LeanRV64D Discv5.Copy.RISCV64
open private reg_eq from ImportedProofs.Secp256k1Sign.DatagramCopyRISCV64

attribute [local irreducible] applyArgs Arm64.Memory.read64 Arm64.Memory.write64

def toPayload (l : LinkLayout) (base : Word) (u : CPU) :=
  entryState l .copyPacket base (applyArgs packetArgs u)

theorem payload_entry {b : Buffers} {i : Input} {p : Placement} {s : RegisterMachine}
    (l : LinkLayout) (base : Word) (u : CPU) (pc : u.pc = base+66)
    (ctx : u.reg 26 = b.scratch) (ev : u.reg 9 = b.event)
    (valid : i.Valid) (data : Encoded b i u.mem.read8) (sep : Apart (b.event+48) 8 (b.scratch+8080) 24)
    (view : RegistersAgree s (toPayload l base u))
    (ready : Entry p (target l base .copyPacket) s) :
    let t := toPayload l base u
    MoveEntry (b.dataSite (target l base .copyPacket) (base+112) (u.reg 2) i.packet.size) p s ∧
      t.mem = packetMemory u.mem b ∧ t.reg 18 = b.scratch+8080 ∧ t.reg 26 = b.scratch ∧
      t.reg 9 = b.event := by
  obtain ⟨ip,sp,event,root,start,mem,dst,src,len⟩ := packet_effect u
  rw [pc,BitVec.add_assoc] at ip
  have eq : (applyArgs packetArgs u).mem = packetMemory u.mem b := by
    rw [mem,ctx,ev]
    simp only [packetMemory,writePrefix,BitVec.add_assoc]
    rfl
  have size : ((applyArgs packetArgs u).reg 12).toNat = i.packet.size := by
    rw [len,eq,ev]
    exact (staged data sep valid).2
  let t := toPayload l base u
  have keep (r : BitVec 5) (hr : r ≠ 1) : t.reg r = (applyArgs packetArgs u).reg r := by
    have ne : 1 ≠ r.toNat := by
      intro h
      exact hr (BitVec.eq_of_toNat_eq h.symm)
    simp [t,toPayload,entryState,CPU.put,CPU.reg,ne]
  have back : t.reg 1 = base+112 := by
    simp (config := {decide := true}) [t,toPayload,entryState,CPU.put,CPU.reg,CPU.advance,ip,BitVec.add_assoc]
  have memory : t.mem = (applyArgs packetArgs u).mem := by simp [t,toPayload,entryState,CPU.put]
  refine ⟨⟨ready,?_,?_,?_,?_,?_⟩,memory.trans eq,
    (keep 18 (by decide)).trans (start.trans (congrArg (· + 8080) ctx)),
    (keep 26 (by decide)).trans (root.trans ctx),(keep 9 (by decide)).trans (event.trans ev)⟩
  · have h : s.regs.get? .x10 = some _ := reg_eq (view.gprs 10)
    rw [Copy.RISCV64.pointer,h,Option.getD_some]
    exact (keep 10 (by decide)).trans (dst.trans (congrArg (· + 8104) ctx))
  · have h : s.regs.get? .x11 = some _ := reg_eq (view.gprs 11)
    rw [sourcePointer,h,Option.getD_some]
    exact (keep 11 (by decide)).trans (src.trans (congrArg (· + 56) ev))
  · have h : s.regs.get? .x12 = some _ := reg_eq (view.gprs 12)
    rw [count,h,Option.getD_some]
    exact (congrArg BitVec.toNat (keep 12 (by decide))).trans size
  · exact (reg_eq (view.gprs 2)).trans (congrArg some ((keep 2 (by decide)).trans sp))
  · have h : s.regs.get? .x1 = some _ := reg_eq (view.gprs 1)
    rw [link,h,Option.getD_some]
    exact back

end Discv5.OnDatagram.RISCV64
