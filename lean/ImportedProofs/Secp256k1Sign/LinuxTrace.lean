import ImportedProofs.Secp256k1Sign.LinuxField
import ImportedProofs.Secp256k1Sign.LinuxText

namespace Discv5.IDSign.RISCV64.Linux
open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.RISCV64.SailPort
open Crypto.Secp256k1 Crypto.Secp256k1.Sign
open Crypto.Secp256k1.Sign.RISCV64
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.Secp256k1.PointAdd.RISCV64 (fieldImage)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)
set_option maxRecDepth 40000
set_option maxHeartbeats 5200000

variable {base : Addr} {layout : TranslatedMemory} {ordinary : Addr → Prop}

/-- The signer switches instruction vocabulary on entry to HMAC and SHA,
    always retaining the machine, the access events and the peer schedule. -/
inductive Trace (base : Addr) (layout : TranslatedMemory) (ordinary : Addr → Prop) :
    RegisterMachine → List (Option (PeerWrite layout ordinary)) →
    List (List Access) → List instruction → RegisterMachine → Prop where
  | curve {m peers events asts out}
      (h : UserPeerTrace layout ordinary m peers events asts out) (effects : NativeEffects m out) :
      Trace base layout ordinary m peers events asts out
  | mac {m peers events asts out}
      (h : MacTrace (base + destination .mac) layout ordinary m peers events asts out) :
      Trace base layout ordinary m peers events asts out
  | join {m u out a b e f xs ys}
      (first : Trace base layout ordinary m a e xs u)
      (last : Trace base layout ordinary u b f ys out) :
      Trace base layout ordinary m (a ++ b) (e ++ f) (xs ++ ys) out

private theorem path_append {m u out a b xs ys}
    (left : PeerLocalPath layout ordinary m a xs u)
    (right : PeerLocalPath layout ordinary u b ys out) :
    PeerLocalPath layout ordinary m (a ++ b) (xs ++ ys) out := by
  induction left with
  | nil => exact right
  | cons retired frame _ ih => exact .cons retired frame (ih right)

theorem Trace.path {m out peers events asts}
    (h : Trace base layout ordinary m peers events asts out) :
    PeerLocalPath layout ordinary m peers asts out := by
  induction h with
  | curve h _ => exact h.path
  | mac h => exact h.path
  | join _ _ a b => exact path_append a b

theorem Trace.length {m out peers events asts}
    (h : Trace base layout ordinary m peers events asts out) :
    asts.length = events.length ∧ peers.length = events.length := by
  induction h with
  | curve h effects =>
    clear effects
    induction h with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp_all only [List.length_cons, and_self]
  | mac h =>
    induction h with
    | nil => exact ⟨rfl,rfl⟩
    | cons => simp_all only [List.length_cons, and_self]
  | join _ _ a b => simp only [List.length_append, a.1, a.2, b.1, b.2, and_self]

theorem Live.field_loaded {s : CPU} (live : Live base s) (j : Fin 9)
    (active : ∃ b, (scalarAt j).right = some b) :
    Loaded (field_program (fieldKind j) (fieldAddr base j)) s.mem := by
  refine ⟨fun _ => live.field j active, ?_⟩
  intro _ i hi
  change i < byteLength (fieldImage (fieldKind j)) at hi
  exact live.immutable (fieldAddr base j + BitVec.ofNat 64 i)
    (.inr (.inr (.inr (.inr (.inr ⟨j,active,i,by omega,rfl⟩)))))

end Discv5.IDSign.RISCV64.Linux
