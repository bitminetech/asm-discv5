import ImportedProofs.Secp256k1PointAffine.RISCV64.UserFetchWindow
import ImportedProofs.Discv5ReseedRISCV64.Trace

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.X25519.Invert.RISCV64 (Op)
open Discv5.Reseed.RISCV64

theorem native_fetch_grants {layout : TranslatedMemory} {m : RegisterMachine}
    {s : CPU} (authority : FetchAuthority layout m s) (even : s.pc.toNat % 2 = 0)
    (executable : s.mem.canExec s.pc 4 = true)
    (width : Nat) {a : Addr} {n : Nat} (seen : Access.fetch a n ∈ fetchGranules s.pc width) :
    VirtualRead layout m s.mem a n (.InstructionFetch ()) := by
  by_cases aligned : s.pc.toNat % 4 = 0
  · have same : Access.fetch a n = .fetch s.pc 4 := by simpa [fetchGranules, aligned] using seen
    cases same
    exact authority s.pc 4 (.inr rfl) aligned executable
  · have first : s.mem.canExec s.pc 2 = true := by
      simpa using subExec s.mem s.pc executable 0 (by decide)
    by_cases short : width = 2
    · have same : Access.fetch a n = .fetch s.pc 2 := by simpa [fetchGranules, aligned, short] using seen
      cases same
      exact authority s.pc 2 (.inl rfl) even first
    · have whereRead : Access.fetch a n = .fetch s.pc 2 ∨ Access.fetch a n = .fetch (s.pc + 2#64) 2 := by
        simpa [fetchGranules, aligned, short] using seen
      rcases whereRead with eq | eq
      · cases eq
        exact authority s.pc 2 (.inl rfl) even first
      · cases eq
        exact authority _ 2 (.inl rfl) (nextHalfEven _ even) (subExec s.mem s.pc executable 2 (by decide))

theorem only_fetch {s : CPU} {op : Op} {a : Addr} {n : Nat}
    (seen : Access.fetch a n ∈ op.accesses s) : a = s.pc ∧ n = op.width := by
  cases op with
  | shiftRight => simpa [Op.accesses, Op.width] using seen
  | core aes =>
    cases aes with
    | core poly =>
      cases poly with
      | core chacha =>
        cases chacha with
        | core hmac =>
          cases hmac <;> try
            simpa [Op.accesses, Op.width, Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.width,
              Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.width,
              Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.width,
              Crypto.HMACSHA256.RISCV64.Op.accesses] using seen
          next insn =>
            cases insn with
            | mk scalar bytes =>
              cases scalar <;> simpa [Op.accesses, Op.width, Crypto.AES128CTR.RISCV64.Op.accesses,
                Crypto.AES128CTR.RISCV64.Op.width, Crypto.Poly1305.RISCV64.Op.accesses,
                Crypto.Poly1305.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.accesses,
                Crypto.ChaCha20.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses,
                Crypto.HMACSHA256.RISCV64.Op.width, Crypto.RISCV64.Op.accesses] using seen
        | addImmediateWord => simpa [Op.accesses, Op.width, Crypto.AES128CTR.RISCV64.Op.accesses,
            Crypto.AES128CTR.RISCV64.Op.width, Crypto.Poly1305.RISCV64.Op.accesses,
            Crypto.Poly1305.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.accesses] using seen
      | mul | sltu => simpa [Op.accesses, Op.width, Crypto.AES128CTR.RISCV64.Op.accesses,
          Crypto.AES128CTR.RISCV64.Op.width, Crypto.Poly1305.RISCV64.Op.accesses] using seen
    | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative =>
      simpa [Op.accesses, Op.width, Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.width] using seen

theorem user_step_loan {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    {parent : BorrowScope} (seen : ∀ a, layout.observed a → parent.protected a)
    (authority : FetchAuthority layout m s) (even : s.pc.toNat % 2 = 0)
    (executable : s.mem.canExec s.pc 4 = true)
    {op : Op} (owner : ∀ a ∈ op.accesses s, CallAccess parent (memoryEvent a))
    {a actual : Access} (listed : a ∈ op.accesses s) (granule : actual ∈ nativeObservation a) :
    CallAccess parent (memoryEvent actual) := by
  cases a with
  | read | write =>
    have eq : actual = _ := List.mem_singleton.mp granule
    subst actual
    exact owner _ listed
  | fetch atPC width =>
    obtain ⟨rfl, rfl⟩ := only_fetch listed
    cases actual with
    | read | write =>
      simp only [nativeObservation, fetchGranules] at granule
      split at granule <;> (try split at granule) <;> simp at granule
    | fetch a n =>
      have grant := native_fetch_grants authority even executable op.width granule
      refine ⟨?_, fun _ impossible => impossible.elim, fun _ impossible => impossible, fun _ impossible => impossible⟩
      rintro _ ⟨j, hj, rfl⟩
      exact seen _ (grant.observedBytes j hj)

end Discv5.Imported.Secp256k1PointAffine.RISCV64
