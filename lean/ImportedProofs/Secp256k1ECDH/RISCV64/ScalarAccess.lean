import ImportedProofs.Secp256k1ECDH.RISCV64.ScalarGrant
import Proofs.AES128CTR.RISCV64Fragments
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Access Reg Addr Width)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants dataGrants_append execute)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Secp256k1PublicKey.RISCV64 (readScalar)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def fixedRead (base : Reg) (size : Width) : BaseOp → Bool
  | .core (.core (.scalar ⟨.load w _ src off, _⟩)) =>
    decide (src = base ∧ w = size ∧ off.toNat % size.bytes = 0 ∧ off.toNat + size.bytes ≤ 32)
  | .core (.core (.scalar ⟨.slli .., _⟩))
  | .core (.core (.scalar ⟨.or .., _⟩))
  | .core (.core (.scalar ⟨.and .., _⟩))
  | .core (.core (.scalar ⟨.addi .., _⟩))
  | .core (.core (.scalar ⟨.branch .., _⟩))
  | .core (.core (.sub ..)) | .sltu .. => true
  | _ => false

private def window (s : CPU) (base : Reg) (size : Width) : Prop :=
  ∀ off : Addr, off.toNat % size.bytes = 0 → off.toNat + size.bytes ≤ 32 →
    (Access.read (s.reg base + off) size).permitted s.mem = true

private theorem fixed_read_grant (op : BaseOp) (s : CPU) {base : Reg} {size : Width}
    (ok : fixedRead base size op = true) (read : window s base size) :
    ((op.accesses s).drop 1).all (Access.permitted s.mem) = true := by
  cases op with
  | mul => contradiction
  | sltu => rfl
  | core ch =>
    cases ch with
    | addImmediateWord => contradiction
    | core hm =>
      cases hm with
      | sub => rfl
      | lui | jal => contradiction
      | scalar native =>
        obtain ⟨instruction, width⟩ := native
        cases instruction <;> simp [fixedRead] at ok
        case load w dst src off =>
          obtain ⟨rfl, rfl, aligned, fits⟩ := ok
          change ((Access.read (s.reg src + off) w).permitted s.mem && true) = true
          rw [read off aligned fits]; rfl
        all_goals rfl

private def lower (op : BaseOp) : Op := .core (.core op)

private theorem fixed_reads (ops : List BaseOp) (s : CPU) (base : Reg) (size : Width)
    (shape : ops.all (fun op => fixedRead base size op && ((lower op).registerTarget != some base)) = true)
    (access : window s base size) : DataGrants (ops.map lower) s := by
  induction ops generalizing s with
  | nil => exact trivial
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at shape
    refine ⟨fixed_read_grant op s shape.1.1 access, ih ((lower op).step s) shape.2 ?_⟩
    intro off aligned fits
    rw [(lower op).keeps_register s base shape.1.2]
    exact (Crypto.AES128CTR.RISCV64.Op.core op).permitted_after s _ (access off aligned fits)

private def polyBytes : List BaseOp :=
  (readScalar 0).filterMap fun
    | .core op => some op
    | _ => none

private theorem byte_grants (s : CPU) (read : window s 9 .byte) :
    DataGrants ((readScalar 0).map Op.core) s := by
  have view : (readScalar 0).map Op.core = polyBytes.map lower := by decide +kernel
  rw [view]
  exact fixed_reads _ s 9 .byte (by decide +kernel) read

private theorem reads_after (u : CPU) :
    execute ((readScalar 0).map Op.core ++ readOrderAddress) u = atCompare u := by
  simp only [execute, atCompare, List.foldl_append, List.foldl_map, Op.step, runDecoded]

theorem scalar_access (s : CPU)
    (read : ∀ off : Addr, off.toNat < 32 → (Access.read (s.reg 9 + off) .byte).permitted s.mem = true)
    (table : ∀ off : Addr, off.toNat % 8 = 0 → off.toNat + 8 ≤ 32 →
      (Access.read ((atCompare s).reg 30 + off) .double).permitted (atCompare s).mem = true) :
    DataGrants scalarOps s := by
  rw [scalarOps, dataGrants_append, reads_after, dataGrants_append]
  refine ⟨⟨byte_grants s ?_, ?_⟩, fixed_reads _ _ 30 .double (by decide +kernel) table⟩
  · intro off _ inside
    exact read off inside
  · repeat' constructor

open Crypto.RISCV64.Linked (Replay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Secp256k1PointAffine.RISCV64 (Readable.slice)

theorem Entry.scalarGrants {s u : CPU} {events : List (List Access)} (h : Entry s)
    (r : PeerReady s u) (path : Replay (images s.pc) s events u) (pc : u.pc = s.pc + 0x2c#64) :
    DataGrants scalarOps u := by
  apply scalar_access
  · intro off bound
    rw [r.scalarKey]
    apply path.keeps_access
    have inside := caller_region_contains_offset (secret s) h.secretValid off.toNat bound
    rw [BitVec.ofNat_toNat] at inside
    simpa only [secret, Access.permitted, Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and]
      using h.secretRead _ inside
  · intro off aligned fits
    rw [(order_location pc).1, (order_location pc).2]
    apply path.keeps_access
    have view := Readable.slice h.imageRead orderOffset 32 (by decide)
      (by change orderOffset + 32 ≤ 0x28e8; decide)
    have read := view.window (s := s) off.toNat aligned fits
    rw [BitVec.ofNat_toNat] at read
    exact read

end Discv5.Imported.Secp256k1ECDH.RISCV64
