import ImportedProofs.Discv5ENRDecode.RISCV64.ExpandPair

namespace Discv5.ENRDecode.RISCV64.Expand
open Crypto.Secp256k1 Crypto.Secp256k1.Decompress.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
set_option maxHeartbeats 6500000
set_option maxRecDepth 36000

open Crypto.RISCV64 (Reg memoryEvent)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (CallAccess)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (view_octets view_scoped view_rights replay_transport)
open Crypto.Poly1305.RISCV64 (execute)

attribute [local irreducible] inputBytes Decompress.reference

structure Published (s t : CPU) : Prop where
  pc : t.pc = s.reg 1
  sp : t.reg 2 = s.reg 2
  registers : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  value : match Decompress.reference (inputBytes s) with
    | none => t.reg 10 = 5#64
    | some v => t.reg 10 = 0#64 ∧ ∀ i : Fin 64,
        t.mem.read8 (s.reg 11 + BitVec.ofNat 64 i.val) = (v.get i).toBitVec

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  call : Decompress.RISCV64.SamePublic s t

variable {s t : CPU}

theorem view_input (s : CPU) : inputBytes (borrowedView s) = inputBytes s := by
  unfold inputBytes
  rfl

theorem CallableEntry.serial (c : CallableEntry s) :
    ∃ out events, Replay (images s.pc) s events out ∧ Published s out ∧
      events.length ≤ stepBound ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope s) (memoryEvent a) := by
  obtain ⟨u,events,serial,post,bound⟩ := c.in_view.invocation.full
  have loan := serial.borrowed_accesses (view_scoped (scope s) s)
  obtain ⟨out, actual, agree⟩ := replay_transport serial (view_octets (scope s) s) (view_rights (scope s) s)
  have reg (r : Reg) : out.reg r = (execute leave u).reg r := by simp only [CPU.reg, agree.registers]
  refine ⟨out,events,actual,⟨agree.pc.symm.trans post.after.pc,(reg _).trans post.after.stack,
    fun i => (reg _).trans (post.after.restored i),?_⟩,bound,loan⟩
  have a := post.before.value
  rw [agrees,view_input] at a
  have status := (reg _).trans post.after.status
  cases ans : Decompress.reference (inputBytes s) with
  | none =>
    rw [ans] at a
    exact status.trans a.1
  | some v =>
    rw [ans] at a
    refine ⟨status.trans a.1,fun i => ?_⟩
    rw [← agree.memory _,post.after.memory]
    exact a.2 i

theorem SamePublic.serial (h : SamePublic s t) (a : CallableEntry s) (b : CallableEntry t) :
    ∃ events u v, Replay (images s.pc) s events u ∧ Replay (images t.pc) t events v ∧
      u.pc = s.reg 1 ∧ v.pc = t.reg 1 ∧
      (∀ e ∈ events, ∀ x ∈ e, CallAccess (scope s) (memoryEvent x)) ∧
      (∀ e ∈ events, ∀ x ∈ e, CallAccess (scope t) (memoryEvent x)) := by
  have right := b.in_view.invocation
  change Invocation t.pc _ at right
  rw [← h.pc] at right
  have same : Decompress.RISCV64.SamePublic (borrowedView s) (borrowedView t) :=
    ⟨h.call.stack,h.call.input,h.call.output,by rw [view_input,view_input,h.call.bytes],h.call.link⟩
  obtain ⟨u,v,tr,p,q,pc,next⟩ := paired_exit a.in_view.invocation right same
  change Replay (images s.pc) _ _ _ at q
  rw [h.pc] at q
  obtain ⟨w,runA,x⟩ := replay_transport p (view_octets (scope s) s) (view_rights (scope s) s)
  obtain ⟨z,runB,y⟩ := replay_transport q (view_octets (scope t) t) (view_rights (scope t) t)
  exact ⟨tr,w,z,runA,runB,x.pc.symm.trans pc,y.pc.symm.trans next,
    p.borrowed_accesses (view_scoped _ _),q.borrowed_accesses (view_scoped _ _)⟩

end Discv5.ENRDecode.RISCV64.Expand
