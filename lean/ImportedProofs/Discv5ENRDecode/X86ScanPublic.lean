import ImportedProofs.Discv5ENRDecode.X86ScanResult

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)
open Crypto.X86_64 (Event)


variable {base sha keccak : Val} {layout : LinkLayout} {sw kw : UInt32}
  {a b pointAuth verifyAuth : Authority} {s t u v w x y z : Cpu} {extent off : Nat}
  {wire : ByteArray} {rows : Array Record} {one two : List Event} {fuel : Nat}
  {e : Edge} {n : Nat}

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000


variable {i count : Nat} {flags : Val} {prev : Option Record}

theorem step_public (regs : s.regs = v.regs) :
    stepEvents base layout s off wire rows i count prev =
      stepEvents base layout v off wire rows i count prev := by
  cases s
  cases v
  dsimp only at regs
  subst_vars
  cases prev <;> rfl

theorem walk_public (regs : s.regs = v.regs) (i count : Nat) (prev : Option Record) :
    walkEvents base layout s off wire rows i count prev =
      walkEvents base layout v off wire rows i count prev := by
  conv => lhs; rw [walkEvents]
  conv => rhs; rw [walkEvents]
  rw [step_public regs]
  have sp : localBase s = localBase v := by rw [localBase, localBase, regs]
  rw [sp]
  split
  · rfl
  · dsimp only
    split
    · exact congrArg _ (walk_public regs (nextIndex rows i) (count+1) (some (recordAt rows i)))
    · rfl
termination_by rows.size - i
decreasing_by unfold nextIndex; omega

theorem scan_public (regs : s.regs = v.regs) :
    scanEvents base layout s off wire rows = scanEvents base layout v off wire rows := by
  simp only [scanEvents, walk_public regs, localBase, outputBase, regs]

theorem PairWalk.same_result {m l p q : Mem} {one two : Bool}
    (left : PairWalk s off wire rows i count flags prev m l one)
    (right : PairWalk v off wire rows i count flags prev p q two) : one = two := by
  induction left generalizing p q two with
  | endRows done _ =>
    cases right with
    | endRows => rfl
    | invalid | step => omega
  | invalid inside bad => exact (right.reject_early inside bad).symm
  | step inside ok _ _ ih =>
    cases right with
    | endRows => omega
    | invalid _ no => exact False.elim (no ok)
    | step _ _ _ tail => exact ih tail

end Discv5.ENRDecode.X86_64
