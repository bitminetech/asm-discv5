import ImportedProofs.Secp256k1Sign.StepVisitRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open RecordBuild.Change (window)

/-- The child may use its private stack. Only the event bytes and the
    three loop variables have to agree to continue validation. -/
structure Retained (s t : CPU) (n : Nat) : Prop where
  cursor : (t.reg 22) = s.reg 22
  stop : (t.reg 23) = s.reg 23
  count : (t.reg 24) = s.reg 24
  bytes : ∀ i < n, window t.mem.read8 (s.reg 22) i = window s.mem.read8 (s.reg 22) i

variable {s t u : CPU} {n p : Nat} {base : Word} {b : Stream}

theorem Frame.retain (h : Frame s t) (n : Nat) : Retained s t n := by
  refine ⟨h.args 22 (by decide) (by decide),h.args 23 (by decide) (by decide),
    h.args 24 (by decide) (by decide),?_⟩
  rw [h.memory]
  exact fun _ _ => rfl

theorem Retained.trans (h : Retained s t n) (k : Retained t u n) : Retained s u n := by
  refine ⟨k.cursor.trans h.cursor,k.stop.trans h.stop,k.count.trans h.count,fun i hi => ?_⟩
  have same := k.bytes i hi
  rw [h.cursor] at same
  exact same.trans (h.bytes i hi)

theorem Retained.walk (h : Retained s t n) (w : Walk s.mem.read8 (s.reg 22) (s.reg 23) (s.reg 24) b p n) :
    Walk t.mem.read8 (t.reg 22) (t.reg 23) (t.reg 24) b p n := by
  rw [h.cursor,h.stop,h.count]
  exact w.transport h.bytes

theorem advance_visit (h : Retained s t n) (w : Walk s.mem.read8 (s.reg 22) (s.reg 23) (s.reg 24) b p n)
    {size kind : Word} (item : head b p n = .item size kind) (pc : t.pc = base+348) :
    let u := execute (nextCode.map ordinary) t
    u.pc = base+68 ∧ (u.reg 24).toNat = (s.reg 24).toNat+1 ∧
      Walk u.mem.read8 (u.reg 22) (u.reg 23) (u.reg 24) b (p+size.toNat) (n-size.toNat) := by
  have kept := h.walk w
  have view := word_view t.mem (t.reg 22) n
  have x := kept.item view ((kept.inspect view).trans item)
  have a := next_effect t base pc
  obtain ⟨num,walk⟩ := a.walk kept x
  rw [h.count] at num
  exact ⟨a.pc,num,walk⟩

end Discv5.Step.RISCV64
