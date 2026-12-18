import Proofs.Discv5DeriveKeysMetadata
import Proofs.HMACSHA256.ARM64Memory
import Proofs.HMACSHA256.RISCV64ShaEntry

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.ARM64.Imported (canRead_write64 perm_write8)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_perm writeWords_canRead)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

/-- Writes may initialize bytes. Every previously readable byte remains
readable and page permissions are unchanged. -/
structure Forward (m n : Memory) : Prop where
  perm : ∀ p, n.perm p = m.perm p
  read : ∀ p width, m.canRead p width = true → n.canRead p width = true

theorem Forward.refl (m : Memory) : Forward m m := ⟨fun _ => rfl, fun _ _ h => h⟩

theorem Forward.trans {m n o : Memory} (a : Forward m n) (b : Forward n o) : Forward m o :=
  ⟨fun p => (b.perm p).trans (a.perm p), fun p k ok => b.read p k (a.read p k ok)⟩

theorem Forward.write {m n : Memory} (a : Forward m n) (p : Address) (width : Nat) :
    n.canWrite p width = m.canWrite p width := allPerm_eq_of_perm a.perm _ _ _

theorem Forward.executable {m n : Memory} (a : Forward m n) (p : Address) (width : Nat) :
    n.canExec p width = m.canExec p width := allPerm_eq_of_perm a.perm _ _ _

theorem Forward.store {m n : Memory} (a : Forward m n) (p v : Address) :
    Forward m (n.write64 p v) := by
  apply a.trans
  exact ⟨fun q => by simp [Memory.write64, perm_write8], canRead_write64 n p v⟩

theorem Forward.words (m : Memory) (p : Address) (f : Nat → Address) (n : Nat) :
    Forward m (writeWords m p f n) :=
  ⟨writeWords_perm m p f n, writeWords_canRead m p f n⟩

theorem Forward.header {m n : Memory} (a : Forward m n) (p size count : Address) :
    Forward m (putHeader n p size count) :=
  ((a.store _ _).store _ _).store _ _

theorem Stage.forward (b : Stage) (m : Memory) (p : Address) : Forward m (b.update m p) := by
  cases b with
  | ids => exact .refl _
  | secret | salt | label => exact (Forward.refl _).header _ _ _
  | extract => exact ((Forward.refl _).store _ _).header _ _ _
  | expand => exact (((Forward.refl _).store _ _).store _ _).header _ _ _

end Discv5.DeriveKeys
