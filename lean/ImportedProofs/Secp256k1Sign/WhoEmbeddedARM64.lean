import ImportedProofs.Secp256k1Sign.WhoSignPairARM64

namespace Discv5.OnWhoareyou.ARM64.Sign

open Arm64 Crypto.ARM64.Imported
open IDVerify.ARM64 (readVector_octets)
open Discv5.IDSign.ARM64
open Discv5.Imported.Secp256k1Sign.Supplier (status)

set_option maxHeartbeats 2500000
set_option maxRecDepth 34000
attribute [local irreducible] publicKey ephemeral IDSign.reference DeriveKeys.reference

variable {i k : Input} {j : Nat} {s t : State} {u v : Vector UInt8 33}
  {layout : IDSign.ARM64.LinkLayout}

open IDSign.ARM64.Embedded
open Crypto.Baseline (Authority BorrowScope)

variable {a b : Authority} {p q : BorrowScope}

/-- The identity signature executes while the caller retains its surrounding
    frame and executable continuation. Only the status is released. -/
theorem embedded (l : Host layout s a p) (r : Host layout t b q)
    (sep : Separation layout s) (sep' : Separation layout t)
    (first second : BitVec 32)
    (link : s.readReg64 .lr = t.readReg64 .lr)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (aa : Args i j u s) (bb : Args k j v t)
    (pub : SigningPublic i k) (w : waiting i = some j) (one : publicKey (ephemeral i) = some u)
    (two : publicKey (ephemeral k) = some v) (ok : (DeriveKeys.reference (derivation i j)).isSome = true)
    (e : BorrowEnvironment p (fun _ => True)) (f : BorrowEnvironment q (fun _ => True)) (x y : Nat) :
    ∃ before middle after start₁ start₂ out₁ out₂ final₁ final₂,
      Run layout s a e x before middle after start₁ out₁ final₁ ∧
      Run layout t b f y before middle after start₂ out₂ final₂ ∧
      Returned s final₁ (out₁.readReg64 .x0) ∧ Returned t final₂ (out₂.readReg64 .x0) ∧
      (∀ z, p.protected z → ¬(callScope layout s).exclusive z → final₁.mem.cells z = s.mem.cells z) ∧
      (∀ z, q.protected z → ¬(callScope layout t).exclusive z → final₂.mem.cells z = t.mem.cells z) ∧
      out₁.readReg64 .x0 = out₂.readReg64 .x0 := by
  apply l.pair r first second e f x y sep sep' (aa.public bb pc sp link pub)
  rw [aa.input,bb.input]
  exact pub.code j w u v one two ok

end Discv5.OnWhoareyou.ARM64.Sign
