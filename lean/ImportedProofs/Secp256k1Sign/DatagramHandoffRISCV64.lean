import ImportedProofs.Secp256k1Sign.DatagramDecoder
import ImportedProofs.Secp256k1Sign.DatagramPayloadRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

attribute [local irreducible] applyArgs Arm64.Memory.read64

def toDecoder (l : LinkLayout) (base : Word) (s : CPU) :=
  entryState l .packetDecode base (applyArgs decodeArgs s)

def decodeSite (l : LinkLayout) (base : Word) (b : Buffers) (stack : Word) :=
  b.decoder (target l base .packetDecode) (base+130) stack

theorem handoff (l : LinkLayout) (base : Word) (b : Buffers) (s : CPU)
    (pc : s.pc = base+112) (ctx : s.reg 26 = b.scratch) (packet : s.reg 18 = b.scratch+8080)
    (state : s.mem.read64 (b.scratch+8) = b.state) :
    let t := toDecoder l base s
    t.pc = target l base .packetDecode ∧ t.reg 1 = base+130 ∧
    t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 26 = b.scratch ∧
    t.reg 10 = b.scratch+8080 ∧ t.reg 11 = b.state+72 ∧ t.reg 12 = b.scratch+136 := by
  obtain ⟨ip,mem,sp,root,src,id,out⟩ := decode_effect s
  rw [pc,BitVec.add_assoc] at ip
  rw [ctx,state] at id
  let t := toDecoder l base s
  have keep (r : BitVec 5) (hr : r ≠ 1) : t.reg r = (applyArgs decodeArgs s).reg r := by
    have ne : 1 ≠ r.toNat := by
      intro h
      exact hr (BitVec.eq_of_toNat_eq h.symm)
    simp [t,toDecoder,entryState,CPU.put,CPU.reg,ne]
  have back : t.reg 1 = base+130 := by
    simp (config := {decide := true}) [t,toDecoder,entryState,CPU.put,CPU.reg,CPU.advance,ip,BitVec.add_assoc]
  have memory : t.mem = (applyArgs decodeArgs s).mem := by simp [t,toDecoder,entryState,CPU.put]
  exact ⟨rfl,back,memory.trans mem,(keep 2 (by decide)).trans sp,(keep 26 (by decide)).trans (root.trans ctx),
    (keep 10 (by decide)).trans (src.trans packet),(keep 11 (by decide)).trans id,
    (keep 12 (by decide)).trans (out.trans (congrArg (· + 136) ctx))⟩

end Discv5.OnDatagram.RISCV64
