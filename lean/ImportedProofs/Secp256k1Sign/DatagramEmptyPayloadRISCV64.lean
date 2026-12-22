import ImportedProofs.Secp256k1Sign.DatagramEmptyMiddleRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

variable {m n o z v : RegisterMachine} {s t u : CPU} {xs ys : List Copy.RISCV64.Access}

open Discv5.Copy.RISCV64 (Call Entry)
open Discv5.RecordChange.RISCV64 (projection)

open Crypto.ARM64.Imported (read8_write64_outside_ne)

theorem store_text (p : Addr) (lo : 0x60000 ≤ p.toNat) (hi : p.toNat < 0x70000)
    {q : Addr} (x : executable q) (m : Memory) (w : Addr) :
    (m.write64 p w).read8 q = m.read8 q := by
  apply read8_write64_outside_ne
  intro i eq
  have low := x.2
  rw [eq,BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)]
    at low
  omega

attribute [local irreducible] applyArgs Arm64.Memory.read64 Arm64.Memory.write64

theorem payload_text_at (u : CPU) (keep : Text u)
    (ctx : u.reg 26 = buffers.scratch) (ev : u.reg 9 = buffers.event) :
    Text (toPayload .linuxNode cpu.pc u) := by
  obtain ⟨_,_,_,_,_,mem,_⟩ := packet_effect u
  have eq : (toPayload .linuxNode cpu.pc u).mem = (applyArgs packetArgs u).mem := by
    simp [toPayload,entryState,CPU.put]
  intro q x
  rw [eq,mem,ctx,ev]
  rw [store_text _ (by decide +kernel) (by decide +kernel) x,
    store_text _ (by decide +kernel) (by decide +kernel) x,
    store_text _ (by decide +kernel) (by decide +kernel) x]
  exact keep q x

theorem payload_ready (u : CPU) (pc : u.pc = cpu.pc+66)
    (top : u.reg 2 = frameSP cpu) (ctx : u.reg 26 = buffers.scratch)
    (ev : u.reg 9 = buffers.event) (data : Encoded buffers input u.mem.read8)
    (before : Text u) (step : Running runtime o (toPayload .linuxNode cpu.pc u)) :
    Entry placement 0x41120 o := by
  obtain ⟨ip,sp,_,_,_,mem,dst,src,len⟩ := packet_effect u
  rw [pc,BitVec.add_assoc] at ip
  have eq : (applyArgs packetArgs u).mem = packetMemory u.mem buffers := by
    rw [mem,ctx,ev]
    simp only [packetMemory,writePrefix,BitVec.add_assoc]
    rfl
  have size : ((applyArgs packetArgs u).reg 12).toNat = input.packet.size := by
    rw [len,eq,ev]
    exact (staged data space.count valid).2
  let t := toPayload .linuxNode cpu.pc u
  have keep (r : BitVec 5) (hr : r ≠ 1) : t.reg r = (applyArgs packetArgs u).reg r := by
    have ne : 1 ≠ r.toNat := by
      intro h
      exact hr (BitVec.eq_of_toNat_eq h.symm)
    simp [t,toPayload,entryState,CPU.put,CPU.reg,ne]
  have back : t.reg 1 = cpu.pc+112 := by
    simp (config := {decide := true}) [t,toPayload,entryState,CPU.put,CPU.reg,CPU.advance,ip,BitVec.add_assoc]
  have memory : t.mem = (applyArgs packetArgs u).mem := by simp [t,toPayload,entryState,CPU.put]
  refine copy_entry step (payload_text_at u before ctx ev) (by rfl)
    ((keep 2 (by decide)).trans (sp.trans top)) ?_ ?_ ?_ ?_
  · rw [back];decide +kernel
  · rw [back];decide +kernel
  · rw [keep 10 (by decide),dst,ctx,keep 12 (by decide),size];decide +kernel
  · rw [keep 11 (by decide),src,ev,keep 12 (by decide),size];decide +kernel

variable (a : OpenRun runtime placement buffers input m)
  (first : Call (target .linuxNode cpu.pc .copyEndpoint) m n xs)
  (post : t = projection flat n (toEndpoint runtime.link runtime.initial))

include a first post

theorem grant (step : Running runtime o (toPayload .linuxNode cpu.pc (normalized t))) :
    Entry placement 0x41120 o := by
  have e := endpoint_return a first post
  obtain ⟨ip,_,top,arg,reg⟩ := normalize_effect t cpu.pc e.pc
  apply payload_ready _ ip (top.trans e.top) (reg.trans e.ctx) (arg.trans e.event) _ _ step
  · rw [e.memory];exact e.seen
  · unfold Text;rw [e.memory];exact e.text

end Discv5.OnDatagram.RISCV64.Example
