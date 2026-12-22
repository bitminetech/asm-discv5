import ImportedProofs.Secp256k1Sign.StepVisitX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open RecordBuild.Change (window)

/-- The child may use its private stack. Only the event bytes and the
    three loop variables have to agree to continue validation. -/
structure Retained (s t : Cpu) (n : Nat) : Prop where
  cursor : (position t) = position s
  stop : (limit t) = limit s
  count : (eventCount t) = eventCount s
  bytes : ∀ i < n, window t.mem.read (position s) i = window s.mem.read (position s) i

variable {s t u : Cpu} {n p : Nat} {base : Word} {b : Stream}

theorem Frame.retain (h : Frame s t) (n : Nat) : Retained s t n := by
  refine ⟨h.cursor,?_,?_,?_⟩
  · rw [limit,limit,h.memory,h.stack]
  · rw [eventCount,eventCount,h.memory,h.stack]
  rw [h.memory]
  exact fun _ _ => rfl

theorem Retained.trans (h : Retained s t n) (k : Retained t u n) : Retained s u n := by
  refine ⟨k.cursor.trans h.cursor,k.stop.trans h.stop,k.count.trans h.count,fun i hi => ?_⟩
  have same := k.bytes i hi
  rw [h.cursor] at same
  exact same.trans (h.bytes i hi)

theorem Retained.walk (h : Retained s t n) (w : Walk s.mem.read (position s) (limit s) (eventCount s) b p n) :
    Walk t.mem.read (position t) (limit t) (eventCount t) b p n := by
  rw [h.cursor,h.stop,h.count]
  exact w.transport h.bytes

theorem advance_visit (h : Retained s t n) (w : Walk s.mem.read (position s) (limit s) (eventCount s) b p n)
    {size kind : Word} (item : head b p n = .item size kind) (pc : t.rip = base+478)
    (live : t.ms = none) (back : canonical (base+77) = true) (apart : separated t n) :
    let u := execute nextCode t
    u.rip = base+77 ∧ (eventCount u).toNat = (eventCount s).toNat+1 ∧
      Walk u.mem.read (position u) (limit u) (eventCount u) b (p+size.toNat) (n-size.toNat) := by
  have kept := h.walk w
  have view := qword_view t.mem (position t) n
  have x := kept.item view ((kept.inspect view).trans item)
  have a := next_effect t base pc live back
  obtain ⟨num,walk⟩ := a.walk kept x apart
  rw [h.count] at num
  exact ⟨a.pc,num,walk⟩

end Discv5.Step.X86_64
