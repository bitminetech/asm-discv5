import ImportedProofs.Discv5MessageDecrypt.RISCV64.OpenUserFetch
import Proofs.AES128GCMAD.RISCVFragments

namespace Discv5.MessageDecrypt.RISCV64

open Crypto.RISCV64 (Addr CPU Access memoryEvent)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk runDecoded observations DataGrants)
open Crypto.AES128GCMAD.RISCV64 (instructions Code checkFragment)
open Crypto.Keccak256 (DecodedBytes byteLength decodeSequence instructionAt decodedBytes)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.Poly1305.RISCV64 (CodeGrants executableAt)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)

inductive OpenSerial (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : OpenSerial base s [] s
  | step {s out : CPU} {op : Op} {off : Nat} {tail : List (List Access)}
      (decoded : DecodedBytes decodeChunk Op.width instructions 0 off op)
      (pc : s.pc = base + BitVec.ofNat 64 off)
      (code : Code base s) (aligned : off % 2 = 0)
      (fits : off + op.width ≤ byteLength instructions)
      (permitted : (op.accesses s).all (Access.permitted s.mem) = true)
      (rest : OpenSerial base (op.step s) tail out) :
      OpenSerial base s (op.accesses s :: tail) out

theorem OpenSerial.append {base : Addr} {s t out : CPU} {first last : List (List Access)}
    (before : OpenSerial base s first t) (after : OpenSerial base t last out) :
    OpenSerial base s (first ++ last) out := by
  induction before with
  | nil => exact after
  | step parsed pc code aligned fits allowed _ ih =>
    exact .step parsed pc code aligned fits allowed (ih after)

theorem OpenSerial.borrowed_accesses {base : Addr} {s out : CPU} {events : List (List Access)}
    {scope : BorrowScope} (run : OpenSerial base s events out)
    (permissions : ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => simp
  | @step s out op off tail _ _ _ _ _ allowed _ ih =>
    intro e seen a belongs
    rcases List.mem_cons.mp seen with rfl | later
    · exact permitted_access_borrow permissions a (List.all_eq_true.mp allowed _ belongs)
    · exact ih (permissions.preserved (op.permissions s)) e later a belongs

private theorem decoded_site {off : Nat} {op : Op}
    (selected : instructionAt (decodeSequence decodeChunk Op.width (byteLength instructions)
        0 instructions) off = some op) :
    Nonempty (DecodedBytes decodeChunk Op.width instructions 0 off op) := by
  unfold instructionAt at selected
  obtain ⟨sites, parsed, found⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨entry, lookup, val⟩ := Option.bind_eq_some_iff.mp found
  have same : entry = (off, op) :=
    Prod.ext (by simpa using List.find?_some lookup) (Option.some.inj val)
  have present := List.mem_of_find?_eq_some lookup
  rw [same] at present
  exact decodedBytes parsed present

private theorem fetch_head (op : Op) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: (op.accesses s).drop 1 := by
  cases op with
  | core core =>
    cases core with
    | core core =>
      cases core with
      | core instruction => cases instruction <;> rfl
      | addImmediateWord => rfl
    | mul | sltu => rfl
  | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl

set_option maxRecDepth 11500 in
theorem open_fragment {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment off ops = true) (pc : s.pc = base + BitVec.ofNat 64 off)
    (code : Code base s) (exec : CodeGrants instructions base s)
    (data : DataGrants ops s) : OpenSerial base s (observations ops s) (runDecoded ops s) := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨parsed, even, fits, _⟩, straight⟩, rest⟩ := checked
    obtain ⟨site⟩ := decoded_site parsed
    have permit : (op.accesses s).all (Access.permitted s.mem) = true := by
      conv_lhs => rw [fetch_head op s]
      simp only [List.all_cons, Bool.and_eq_true]
      exact ⟨executableAt exec off op.width pc even fits, data.1⟩
    refine .step site pc code even fits permit ?_
    cases tail with
    | nil => exact .nil _
    | cons next later =>
      have nextPc := op.linear_pc (by simpa using straight) s
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at nextPc
      have image : Code base (op.step s) := by
        intro i within
        let p := base + BitVec.ofNat 64 i
        have rx : (s.mem.perm p).x = true :=
          (allPerm_true_iff _ _ _ _).mp exec.executable i within
        have protectedCell : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by simp [rx]
        exact (congrArg UInt8.ofBitVec (read8_of_cell p
          (op.protected_cell s p permit protectedCell))).trans (code i within)
      have nextExec : CodeGrants instructions base (op.step s) := by
        refine ⟨exec.align, ?_⟩
        exact (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s)
          (·.x) base _).trans exec.executable
      exact ih rest nextPc image nextExec data.2

#print axioms open_fragment
end Discv5.MessageDecrypt.RISCV64
