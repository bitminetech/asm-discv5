import ImportedProofs.Discv5ENRDecode.X86PairedHelper
import ImportedProofs.Discv5ENRDecode.X86PairedCrypto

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


open Discv5.Imported.Secp256k1Verify.X86_64 (nativeInput)
open EthLib.Networking.Enr (Enr)

theorem RequiredRecord.unique {k l : ByteArray} {r q : Enr}
    (first : RequiredRecord wire rows r k) (last : RequiredRecord wire rows q l) :
    r = q ∧ k = l := by
  have eq := Except.ok.inj (first.decoded.symm.trans last.decoded)
  subst q
  have same := Option.some.inj (first.publicKey.symm.trans last.publicKey)
  exact ⟨rfl, by cases same; rfl⟩

theorem VerificationInput.unique
    (l : VerificationInput base layout wire rows t) (r : VerificationInput base layout wire rows w) :
    nativeInput (verifyChild base layout t) = nativeInput (verifyChild base layout w) := by
  obtain ⟨_, _, _, required, encoded, args⟩ := l
  obtain ⟨_, _, _, required', encoded', args'⟩ := r
  obtain ⟨rfl, rfl⟩ := required.unique required'
  cases Except.ok.inj (encoded.symm.trans encoded')
  exact args.trans args'.symm

theorem VerdictPath.pair
    (l : VerdictPath base layout a verifyAuth sha keccak sw kw s off wire rows t u)
    (r : VerdictPath base layout a verifyAuth sha keccak sw kw v off wire rows w x)
    (regs : s.regs = v.regs) (gl : TableRights s a) (gr : TableRights v a) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x := by
  cases l with
  | run body check last state pc args eq =>
    cases r with
    | run body' check' last' state' pc' args' eq' =>
      have input := args.unique args'
      refine .trans (body.pair body' regs state state' gl gr (pc.trans pc'.symm))
        (.trans (check.pair check' regs input) (.parent last.1 last'.1 ?_))
      rw [eq, eq', check.run.result.status, check'.run.result.status, input, regs]

theorem AuthPath.pair
    (l : AuthPath base layout a pointAuth verifyAuth sha keccak sw kw s off wire rows t u)
    (r : AuthPath base layout a pointAuth verifyAuth sha keccak sw kw v off wire rows w x)
    (regs : s.regs = v.regs) (gl : TableRights s a) (gr : TableRights v a) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x := by
  cases l with
  | invalid point req fail =>
    cases r with
    | invalid point' req' _ =>
      obtain ⟨_, h⟩ := req
      obtain ⟨_, h'⟩ := req'
      cases (h.unique h').2
      exact point.pair point' regs
    | checked _ _ _ req' ok =>
      obtain ⟨_, h⟩ := req
      obtain ⟨_, h'⟩ := req'
      rw [(h.unique h').2] at fail
      exact False.elim (ok fail)
  | checked point node tail req ok =>
    cases r with
    | invalid _ req' fail =>
      obtain ⟨_, h⟩ := req
      obtain ⟨_, h'⟩ := req'
      rw [← (h.unique h').2] at fail
      exact False.elim (ok fail)
    | checked point' node' tail' req' _ =>
      obtain ⟨_, h⟩ := req
      obtain ⟨_, h'⟩ := req'
      cases (h.unique h').2
      refine .trans (point.pair point' regs)
        (.trans (.parent node.setup node'.setup (node.front.trans node'.front.symm))
          (.trans (.hash node.call node'.call regs ?_ ?_ node.edge node'.edge)
            (tail.pair tail' regs gl gr)))
      · rw [pointPtr, pointPtr, regs]
      · rw [outputBase, outputBase, regs]

end Discv5.ENRDecode.X86_64
