import ImportedProofs.Secp256k1Sign.DatagramEmptyCopyRISCV64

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

def spanBytes (live : Addr → Prop) (a : Addr) (n : Nat) :=
  ∀ j < n, live (a + BitVec.ofNat 64 j)

theorem read_word (h : Running runtime m s) (a : Addr)
    (span : spanBytes runtime.reads a 8)
    (allowed : (Access.read a .double).permitted runtime.initial.mem = true) :
    (Access.read a .double).permitted s.mem = true := by
  have stable := fun p => h.permission p
  have eager := h.eager
  have preserved (p : Addr) (n : Nat) (bound : spanBytes runtime.reads p n)
      (ok : runtime.initial.mem.allNoLazyFree p n = true) :
      s.mem.allNoLazyFree p n = true := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      simp [Arm64.Memory.allNoLazyFree] at ok ⊢
      refine ⟨eager _ (by simpa using bound 0 (by omega)) ok.1,ih _ ?_ ok.2⟩
      intro j hj
      rw [BitVec.add_assoc,show 1#64 = BitVec.ofNat 64 1 from rfl,← BitVec.ofNat_add]
      exact bound _ (by omega)
  simp only [Access.permitted,Arm64.Memory.canRead,Bool.and_eq_true] at allowed ⊢
  refine ⟨allowed.1,?_,preserved _ _ span allowed.2.2⟩
  simpa only [Width.bytes,Arm64.Memory.allPerm,← stable] using allowed.2.1

theorem write_word (h : Running runtime m s) (a : Addr)
    (allowed : (Access.write a .double).permitted runtime.initial.mem = true) :
    (Access.write a .double).permitted s.mem = true := by
  have stable := fun p => h.permission p
  simpa only [Access.permitted,Arm64.Memory.canWrite,Width.bytes,Arm64.Memory.allPerm,← stable]
    using allowed


theorem span {p : Addr} (ok : p.toNat+8 ≤ total) : spanBytes runtime.reads p 8 := by
  intro j hj
  change (p+BitVec.ofNat 64 j).toNat < total
  unfold total at *
  rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega),
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

structure Endpoint (s : CPU) : Prop where
  pc : s.pc = cpu.pc+48
  top : s.reg 2 = frameSP cpu
  event : s.reg 9 = buffers.event
  ctx : s.reg 26 = buffers.scratch
  family : familyWord s ≠ 4#64
  memory : (normalized s).mem = s.mem
  seen : Encoded buffers input s.mem.read8
  text : Text s

variable (a : OpenRun runtime placement buffers input m)
  (first : Call (target .linuxNode cpu.pc .copyEndpoint) m n xs)
  (post : t = projection flat n (toEndpoint runtime.link runtime.initial))

include a first post

theorem endpoint_return : Endpoint t := by
  have steps := a.start.first.project first a.start.view endpoint
  dsimp only at steps
  rw [← post] at steps
  obtain ⟨copied,pc,sp,ev,_,ctx⟩ := steps
  obtain ⟨_,_,_,root,event,_⟩ := entry_shape .linuxNode cpu
  have ptr : t.reg 26 = buffers.scratch := ctx.trans (root.trans a.start.scratch)
  have miss : familyWord t ≠ 4#64 := by
    rw [familyWord,ptr,(a.start.data.copy_from copied).family]
    decide +kernel
  refine ⟨pc,sp,ev.trans (event.trans a.start.event),ptr,miss,?_,?_,?_⟩
  · rw [normalized,if_neg miss,(family_effect t cpu.pc pc).2.1]
  · apply a.start.data.transfer
    intro q source
    apply copied.frame
    exact fun j hj => space.distinct q source (32+j) (by change j < 32 at hj;omega)
      ∘ fun h => by rw [BitVec.ofNat_add,← BitVec.add_assoc];exact h
  · intro q x
    exact (copied.frame q (endpoint_text q (text q x))).trans (entered_text q x)

theorem middle : MiddleAccess t := by
  have e := endpoint_return a first post
  have step := (a.here.copy a.start.first first endpoint rfl endpoint_text).1
  rw [← post] at step
  obtain ⟨_,_,_,event,root⟩ := normalize_effect t cpu.pc e.pc
  refine ⟨?_,fun h => (e.family h).elim,?_⟩
  · simp only [SafeOperands,Segment.operands,List.mem_singleton,forall_eq,e.ctx]
    exact read_word step _ (span (by decide +kernel)) (by decide +kernel)
  · simp only [SafeOperands,Segment.operands,List.mem_cons,List.not_mem_nil,or_false,
      or_imp,forall_and,forall_eq,event,root,e.event,e.ctx,e.memory]
    repeat' constructor
    all_goals first | exact read_word step _ (span (by decide +kernel)) (by decide +kernel) | exact write_word step _ (by decide +kernel)

end Discv5.OnDatagram.RISCV64.Example
