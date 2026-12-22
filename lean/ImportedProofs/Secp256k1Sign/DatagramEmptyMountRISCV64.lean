import ImportedProofs.Secp256k1Sign.DatagramEmptyPayloadRISCV64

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

theorem decode (b : StageRun runtime placement buffers input m n o t xs)
    (second : Call (target runtime.link runtime.initial.pc .copyPacket) o z ys) :
    SafeOperands (projection flat z (toPayload runtime.link runtime.initial.pc (normalized t))) .decode := by
  have h := b.prepared
  have step := (b.here.copy h.next second payload rfl payload_text).1
  have ctx := (h.copied b.begin.start b.first b.project second).2.2.2.1
  simp only [SafeOperands,Segment.operands,List.mem_singleton,forall_eq,ctx]
  exact read_word step _ (span (by decide +kernel)) (by decide +kernel)

structure Mounted (s : CPU) : Prop where
  image : Text s
  top : s.reg 2 = 0xe0000
  link : s.reg 1 = 0x44cf2
  src : s.reg 10 = 0x61f90
  node : s.reg 11 = 0x10048
  out : s.reg 12 = 0x60088

theorem mounted (a : FrontRun runtime placement buffers input m n o z v t u xs ys) :
    Mounted (toDecoder runtime.link runtime.initial.pc u) := by
  have b := a.stage
  have h := b.prepared
  have done := h.copied b.begin.start b.first b.project a.second
  dsimp only at done
  rw [← a.project] at done
  obtain ⟨_,pc,top,ctx,packet⟩ := done
  have ptr : u.mem.read64 (buffers.scratch+8) = buffers.state := by
    rw [a.project]
    exact ((a.copied.state header).word 8 (by decide)).trans pointer
  obtain ⟨_,link,mem,sp,_,src,node,out⟩ := handoff runtime.link runtime.initial.pc buffers u pc ctx packet ptr
  refine ⟨?_,sp.trans top,link,src,node,out⟩
  have e := endpoint_return b.begin b.first b.project
  obtain ⟨_,_,_,arg,reg⟩ := normalize_effect t cpu.pc e.pc
  have keep : Text (normalized t) := by unfold Text;rw [e.memory];exact e.text
  have image := payload_text_at (normalized t) keep (reg.trans e.ctx) (arg.trans e.event)
  have last := (h.next.project a.second b.here.mapped payload).1
  intro q x
  rw [mem,a.project]
  exact (last.frame q (fun j hj => (Nat.not_lt_zero j hj).elim)).trans (image q x)

end Discv5.OnDatagram.RISCV64.Example
