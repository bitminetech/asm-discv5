import ImportedProofs.Discv5LookupAdvance.Remaining

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Reply (upper)
open NodesSend (level nested)

/-- The x86 caller keeps the lookup index on its own stack across both
    children. The other targets hold the index in a callee-saved register. -/
def outer (l : Layout) : Region :=
  ⟨level l + BitVec.ofNat 64 l.linkBytes,
    match l.isa with | .arm64 => 96 | .x86_64 => 80 | .riscv64 => 112⟩

def loan (l : Layout) (code : Address → Prop) (q : Address) :=
  code q ∨ (outer l).Contains q

def footprint (l : Layout) (code : Address → Prop) :=
  Reply.footprint l (loan l code)

structure Envelope (l : Layout) (code : Address → Prop) : Prop where
  top : l.sp.toNat + (upper l).bytes + l.linkBytes + (outer l).bytes ≤ 2^64
  separate : ∀ q, code q → ¬ (outer l).Contains q

def SaveFrame (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ (outer l).Contains q → n.read8 q = m.read8 q

def Temporary (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ nested l q → n.read8 q = m.read8 q

variable {l : Layout} {d : SendMessage.Input} {code : Address → Prop}
  {q : Address} {m n t : Memory} {xs : List (Fin 32)}

theorem outer_pos (l : Layout) : 0 < (outer l).bytes := by
  unfold outer
  cases l.isa <;> simp

theorem Envelope.level_nat (g : Envelope l code) :
    (level l).toNat = l.sp.toNat + (upper l).bytes := by
  have hi := g.top
  have pos := outer_pos l
  rw [level,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem Envelope.outer_valid (g : Envelope l code) : (outer l).Valid := by
  have hi := g.top
  have pos := outer_pos l
  change (level l + BitVec.ofNat 64 l.linkBytes).toNat + (outer l).bytes ≤ 2^64
  rw [BitVec.toNat_add,g.level_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact hi

theorem data_region (g : Space l d (loan l code)) (hit : Reply.Data l q) :
    footprint l code q ∧ ¬ (outer l).Contains q ∧ ¬ nested l q := by
  obtain ⟨f,a,b⟩ := g.data hit
  exact ⟨f,fun o => (g.text _ (.inr o)).2 (.inr hit),fun t => t.elim a b⟩

theorem loan_region (g : Space l d (loan l code)) (hit : loan l code q) :
    footprint l code q ∧ ¬ nested l q := by
  obtain ⟨a,b⟩ := g.text q hit
  exact ⟨.inl hit,fun t => t.elim a (fun p => b (.inl p))⟩

theorem Temporary.trans (a : Temporary l code m n) (b : Temporary l code n t) :
    Temporary l code m t := fun q area miss => (b q area miss).trans (a q area miss)

theorem Temporary.text (a : Temporary l code m n) (g : Space l d (loan l code)) :
    ∀ q, loan l code q → n.read8 q = m.read8 q :=
  fun q hit => a q (loan_region g hit).1 (loan_region g hit).2

def Unchanged (l : Layout) (m n : Memory) :=
  ∀ q, Reply.Data l q → n.read8 q = m.read8 q

theorem SaveFrame.same (h : SaveFrame l code m n) (g : Space l d (loan l code)) :
    Unchanged l m n := fun q a => h q (data_region g a).1 (data_region g a).2.1

theorem Temporary.same (h : Temporary l code m n) (g : Space l d (loan l code)) :
    Unchanged l m n := fun q a => h q (data_region g a).1 (data_region g a).2.2

theorem Unchanged.state (h : Unchanged l m n) (v : l.Valid d) :
    SameBytes m n l.stateArea := ⟨v.state.1,fun q hit => h q (.inl hit)⟩

theorem Unchanged.next (h : Unchanged l m n) (s : StateAt l d code xs m) :
    StateAt l d code xs n := by
  have v := s.space.valid
  have pre : SendMessage.Within (SendMessage.workPrefix l) l.scratch :=
    s.space.scratch_inside (by decide) (by decide)
  have stable : Protected l m n :=
    ⟨⟨pre.1,fun q b => h q (.inr (.inl (pre.2 q b)))⟩,
      ⟨v.actions.1,fun q b => h q (.inr (.inr b))⟩,fun q b _ _ => h q (.inl b)⟩
  refine ⟨s.space,stable.core v s.data,s.room.1,fun j => ?_⟩
  rw [marker_same ((h.state v).inside (record_inside v j.isLt))]
  exact s.room.2 j

end Discv5.LookupAdvance
