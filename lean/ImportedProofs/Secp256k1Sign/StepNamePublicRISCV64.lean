import ImportedProofs.Secp256k1Sign.StepNameRequestRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open RecordBuild.Change (window)

variable {v : CPU} {trace : List OwnedKey.RISCV64.Access}

theorem KeyRun.public_input {place : Discv5.Bucket.RISCV64.Placement} {layout : Discv5.Reseed.RISCV64.TranslatedMemory}
    {m out : RegisterMachine}
    (h : KeyRun l base s t n place layout m out trace)
    (g : NameRequest base v s b p n) (pc : s.pc = base+300) :
    OwnedKey.RISCV64.stackPointer m = s.reg 2 ∧
    Discv5.LogDistance.RISCV64.link m = base+304 ∧
    OwnedKey.RISCV64.key m = v.reg 22 + 24 ∧
    OwnedKey.RISCV64.keyLength m = word b (p+16) ∧
    ∀ i < (word b (p+16)).toNat, OwnedKey.RISCV64.keyByte place m i = Step.key b p i := by
  obtain ⟨k,length,info⟩ := g.args pc
  have size : s.reg 11 = word b (p+16) := by
    rw [length,info.length]
    exact BitVec.ofNat_toNat 64 _
  have r1 := h.before.regs.gprs 1
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl,Option.map_id] at r1
  simp only [id_eq, show (entryState l .ownedKey base s).reg 1 = base+304 from by
    simp [entryState,CPU.reg,CPU.put,CPU.advance,pc,BitVec.add_assoc]] at r1
  have r2 := h.before.regs.gprs 2
  rw [show readGpr m 2 = (m.regs.get? .x2).map id from rfl,Option.map_id] at r2
  simp only [id_eq, show (entryState l .ownedKey base s).reg 2 = s.reg 2 from by
    simp [entryState,CPU.reg,CPU.put]] at r2
  have r10 := h.before.regs.gprs 10
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl,Option.map_id] at r10
  simp only [id_eq, show (entryState l .ownedKey base s).reg 10 = s.reg 10 from by
    simp [entryState,CPU.reg,CPU.put]] at r10
  have r11 := h.before.regs.gprs 11
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl,Option.map_id] at r11
  simp only [id_eq, show (entryState l .ownedKey base s).reg 11 = s.reg 11 from by
    simp [entryState,CPU.reg,CPU.put]] at r11
  refine ⟨by rw [OwnedKey.RISCV64.stackPointer,r2];rfl,by rw [Discv5.LogDistance.RISCV64.link,r1];rfl,by rw [OwnedKey.RISCV64.key,r10];exact info.position,by rw [OwnedKey.RISCV64.keyLength,r11];exact size,?_⟩
  intro i hi
  have fit : i < k := by rw [info.length];exact hi
  rw [OwnedKey.RISCV64.keyByte,OwnedKey.RISCV64.key,r10,Option.getD_some]
  exact (h.bytes i (by rw [size];exact hi)).trans (info.data i fit)

end Discv5.Step.RISCV64
