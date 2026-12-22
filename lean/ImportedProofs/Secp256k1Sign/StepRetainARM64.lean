import ImportedProofs.Secp256k1Sign.StepVisitARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open RecordBuild.Change (window)

/-- The child may use its private stack. Only the event bytes and the
    three loop variables have to agree to continue validation. -/
structure Retained (s t : State) (n : Nat) : Prop where
  cursor : (position t) = position s
  stop : (limit t) = limit s
  count : (eventCount t) = eventCount s
  bytes : ∀ i < n, window t.mem.read8 (position s) i = window s.mem.read8 (position s) i

variable {s t u : State} {n p : Nat} {base : Word} {b : Stream}

theorem Frame.retain (h : Frame s t) (n : Nat) : Retained s t n := by
  refine ⟨h.args 24 (by decide),h.args 25 (by decide),h.args 26 (by decide),?_⟩
  rw [h.memory]
  exact fun _ _ => rfl

theorem Retained.trans (h : Retained s t n) (k : Retained t u n) : Retained s u n := by
  refine ⟨k.cursor.trans h.cursor,k.stop.trans h.stop,k.count.trans h.count,fun i hi => ?_⟩
  have same := k.bytes i hi
  rw [h.cursor] at same
  exact same.trans (h.bytes i hi)

theorem Retained.walk (h : Retained s t n) (w : Walk s.mem.read8 (position s) (limit s) (eventCount s) b p n) :
    Walk t.mem.read8 (position t) (limit t) (eventCount t) b p n := by
  rw [h.cursor,h.stop,h.count]
  exact w.transport h.bytes

theorem advance_visit (h : Retained s t n) (w : Walk s.mem.read8 (position s) (limit s) (eventCount s) b p n)
    {size kind : Word} (item : head b p n = .item size kind) (pc : t.pc = base+444)
    (read : t.mem.canRead (position t) 8 = true) :
    let u := runDecoded nextCode t
    u.pc = base+88 ∧ (eventCount u).toNat = (eventCount s).toNat+1 ∧
      Walk u.mem.read8 (position u) (limit u) (eventCount u) b (p+size.toNat) (n-size.toNat) := by
  have kept := h.walk w
  have view := word_view t.mem (position t) n
  have x := kept.item view ((kept.inspect view).trans item)
  have a := next_effect t base pc read
  obtain ⟨num,walk⟩ := a.walk kept x
  rw [h.count] at num
  exact ⟨a.pc,num,walk⟩

end Discv5.Step.ARM64
