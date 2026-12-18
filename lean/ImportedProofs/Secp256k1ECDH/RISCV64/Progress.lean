import ImportedProofs.Secp256k1ECDH.RISCV64.AffineConstants

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.RISCV64.Linked (Loaded Images Replay)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.Baseline (Region)

structure Progress (s t : CPU) : Prop where
  perm : ∀ p, t.mem.perm p = s.mem.perm p
  read : ∀ p, s.mem.canRead p 1 = true → t.mem.canRead p 1 = true
  loaded : Loaded (images s.pc) t.mem
  wrapper : Text s.pc instructions t

theorem Progress.start {s : CPU} (h : Entry s) (text : Text s.pc instructions s) :
    Progress s s := ⟨fun _ => rfl, fun _ r => r, h.loaded, text⟩

theorem Progress.advance {s t u : CPU} {ι} {family : Images ι} {events}
    (h : Progress s t) (path : Replay family t events u) : Progress s u := by
  refine ⟨fun p => (path.keeps_permissions p).trans (h.perm p), ?_, ?_, h.wrapper.kept path⟩
  · intro p ok
    have grant : (Access.read p .byte).permitted t.mem = true := by
      simpa [Access.permitted, Width.bytes, Nat.mod_one] using h.read p ok
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using path.keeps_access _ grant
  · have code := h.loaded
    clear h
    induction path with
    | nil => exact code
    | step _ allowed _ ih => exact ih (code.after_step allowed)

theorem Progress.same {s t u : CPU} (h : Progress s t) (same : u.mem = t.mem) : Progress s u := by
  refine ⟨?_, ?_, ?_, ?_, h.wrapper.executable.align, ?_⟩
  · rw [same]; exact h.perm
  · rw [same]; exact h.read
  · rw [same]; exact h.loaded
  · rw [same]; exact h.wrapper.loaded
  · rw [same]; exact h.wrapper.executable.executable

theorem ValidationTrace.progress {s t : CPU} {events} (trace : ValidationTrace s t events)
    (h : Entry s) (text : Text s.pc instructions s) : Progress s t := by
  obtain ⟨v, _, before, _, mem⟩ := trace.peerFrame
  exact ((Progress.start h text).advance before).same mem

theorem Progress.readable {s t : CPU} (h : Progress s t) {r : Region} (access : Readable s.mem r) :
    Readable t.mem r := ⟨access.extent, access.aligned, fun p hit => h.read p (access.bytes p hit)⟩

theorem Progress.writable {s t : CPU} (h : Progress s t) {r : Region} (access : Writable s.mem r) :
    Writable t.mem r := by
  refine ⟨access.extent, access.aligned, ?_⟩
  intro p hit
  rw [Arm64.Memory.canWrite, allPerm_eq_of_perm h.perm]
  exact access.bytes p hit

end Discv5.Imported.Secp256k1ECDH.RISCV64
