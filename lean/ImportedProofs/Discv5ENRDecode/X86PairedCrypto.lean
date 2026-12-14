import ImportedProofs.Discv5ENRDecode.X86Paired
import ImportedProofs.Discv5ENRDecode.X86CryptoInputs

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
open Discv5.Hash.X86_64 (allEvents)

variable {base sha keccak : Val} {layout : LinkLayout} {sw kw : UInt32}
  {a b pointAuth verifyAuth : Authority} {s t u v w x y z : Cpu} {extent off : Nat}
  {wire : ByteArray} {rows : Array Record} {one two : List Event} {fuel : Nat}
  {e : Edge} {n : Nat}

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000


variable {key : ByteArray}

theorem PointStep.pair (l : PointStep base layout a pointAuth s t u key one)
    (r : PointStep base layout a pointAuth v w x key two) (regs : s.regs = v.regs) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t (pointTest u) w (pointTest x) := by
  obtain ⟨ops, first, last⟩ := l.call.execution.pair r.call.execution l.call.boundary.start
    (l.call.public_inputs r.call regs)
  have lc : PointCall base layout a pointAuth s t u key ops :=
    ⟨l.call.setup, l.call.call, l.call.boundary, first, l.call.count, l.call.keyBytes, l.call.front, l.call.edge⟩
  have rc : PointCall base layout a pointAuth v w x key ops :=
    ⟨r.call.setup, r.call.call, r.call.boundary, last, r.call.count, r.call.keyBytes, r.call.front, r.call.edge⟩
  have body : Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x := by
    refine ⟨_, .point lc, ?_⟩
    have stack : localBase s = localBase v := by rw [localBase, localBase, regs]
    have out : outputBase s = outputBase v := by rw [outputBase, outputBase, regs]
    rw [lc.front, lc.edge, stack, out, ← rc.front, ← rc.edge]
    exact .point rc
  exact body.trans (.parent l.branch r.branch
    (trace959 first.result.live last.result.live (lc.result.1.trans rc.result.1.symm)))

open Discv5.Imported.Secp256k1Verify.X86_64 (nativeInput)

theorem VerifyStep.pair (l : VerifyStep base layout a verifyAuth s t u one)
    (r : VerifyStep base layout a verifyAuth v w x two) (regs : s.regs = v.regs)
    (args : nativeInput (verifyChild base layout t) = nativeInput (verifyChild base layout w)) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x := by
  obtain ⟨ops, first, last⟩ := l.run.pair r.run l.boundary.ip (l.public_inputs r regs args)
  have lc : VerifyStep base layout a verifyAuth s t u ops :=
    ⟨l.setup, l.call, l.boundary, first, l.front, l.edge⟩
  have rc : VerifyStep base layout a verifyAuth v w x ops :=
    ⟨r.setup, r.call, r.boundary, last, r.front, r.edge⟩
  have stack : localBase s = localBase v := by rw [localBase, localBase, regs]
  refine ⟨_, .verify lc, ?_⟩
  rw [lc.front, lc.edge, stack, ← rc.front, ← rc.edge]
  exact .verify rc

end Discv5.ENRDecode.X86_64
