import Proofs.Discv5DeriveKeysRISCV64Resume

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU Memory)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.Baseline (Region)

structure AccessFrame (m n : Memory) : Prop where
  perm : ∀ p, n.perm p = m.perm p
  read : ∀ p, m.canRead p 1 = true → n.canRead p 1 = true

variable {m n o : Memory}

theorem AccessFrame.ofForward (h : Forward m n) : AccessFrame m n :=
  ⟨h.perm, fun p => h.read p 1⟩

theorem AccessFrame.trans (h : AccessFrame m n) (k : AccessFrame n o) : AccessFrame m o :=
  ⟨fun p => (k.perm p).trans (h.perm p), fun p read => k.read p (h.read p read)⟩

theorem AccessFrame.readable (h : AccessFrame m n) {r : Region} (g : Readable m r) : Readable n r :=
  ⟨g.extent, g.aligned, fun p inside => h.read p (g.bytes p inside)⟩

theorem AccessFrame.writable (h : AccessFrame m n) {r : Region} (g : Writable m r) : Writable n r :=
  ⟨g.extent, g.aligned, fun p inside => by
    change n.allPerm _ p 1 = true
    rw [allPerm_eq_of_perm h.perm]; exact g.bytes p inside⟩

theorem AccessFrame.replay {s t : CPU} {ι} {family : Crypto.RISCV64.Linked.Images ι} {events}
    (trace : Replay family s events t) : AccessFrame s.mem t.mem := by
  refine ⟨trace.keeps_permissions, ?_⟩
  intro p read
  have grant : (Crypto.RISCV64.Access.read p .byte).permitted s.mem = true := by
    simpa [Crypto.RISCV64.Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using read
  simpa [Crypto.RISCV64.Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using trace.keeps_access _ grant

theorem Entered.progress {s u t : CPU} {layout : LinkLayout} {events} (e : Entered s u)
    (call : Discv5.Imported.Secp256k1ECDH.RISCV64.Call (ecdhEntry layout s u) t events (inputs s)) :
    AccessFrame s.mem t.mem := by
  have ready := call.run.progress (.start call.entry.entry call.entry.text)
  exact (AccessFrame.ofForward (e.forward layout)).trans ⟨ready.perm, ready.read⟩

end Discv5.DeriveKeys.RISCV64
