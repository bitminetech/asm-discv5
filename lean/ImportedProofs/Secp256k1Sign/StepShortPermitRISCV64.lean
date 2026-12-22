import ImportedProofs.Secp256k1Sign.StepShortAccessRISCV64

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

namespace Example

def held (q : Word) : Prop := q.toNat < 700000 ∨ 917392 ≤ q.toNat

theorem low (secret : Bool) {q} (h : userByte (cpu secret) (input secret) q) : q.toNat < 700000 := by
  change Within 131072#64 245392 q ∨ Within 589824#64 24 q at h
  rcases h with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩ <;>
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat] <;> omega

theorem stack (secret : Bool) : HeldStack held (cpu secret) := by
  intro k hk
  rw [show frameSP (cpu secret) = 917392#64 from by cases secret <;> rfl]
  right
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem borrowed (secret : Bool) : BeforeWrites held (cpu secret) (input secret) := by
  refine ⟨fun _ h => .inl ((low secret) h),?_⟩
  intro q hq
  have bound := (low secret) hq
  intro k hk bad
  rw [show RecordChange.RISCV64.frameSP (cpu secret) = 917392#64 from by cases secret <;> rfl] at bad
  simp only [bad,BitVec.toNat_add,BitVec.toNat_ofNat] at bound
  omega

theorem survey (secret : Bool) : SurveyAccess held .linuxNode 2097152 (cpu secret) (input secret) := by
  refine ⟨(size secret),?_⟩
  · intro room
    exact False.elim ((by decide : ¬65536 ≤ (8 : Nat)) room)

theorem short (secret : Bool) : (input secret).check = .short := by cases secret <;> decide +kernel

theorem permit (secret : Bool) : Permit held held held .linuxNode 2097152 (cpu secret) (input secret) := by
  refine ⟨(entry secret),(survey secret),(stack secret),fun _ h => h,(borrowed secret),?_,?_,?_⟩
  · intro t h _
    have small : scratchBytes (cpu secret) < 65536 := by rw [size secret]; exact (by decide : 8 < (65536 : Nat))
    obtain ⟨_,_,run⟩ := h.run
    unfold scratchBytes at small
    rw [if_pos small] at run
    subst t
    exact (exit secret)
  · intro t es _ ok
    rw [(short secret)] at ok
    contradiction
  · intro t es v y z _ ok
    rw [(short secret)] at ok
    contradiction

theorem witness (secret : Bool) : ∃ t x v, Completed held held held .linuxNode 2097152 (cpu secret) t x v (input secret) ∧
    v.reg 10 = 1 ∧ RolledBack (cpu secret) v (input secret) := by
  obtain ⟨t,x,v,done⟩ := (permit secret).complete
  have returned := done.exit.result
  rw [(short secret)] at returned
  exact ⟨t,x,v,done,returned,done.rollback (permit secret) (by rw [(short secret)]; decide)⟩

end Example

end Discv5.Step.RISCV64
