import ImportedProofs.Discv5ENRDecode.X86Paired
import ImportedProofs.Discv5ENRDecode.X86AuthCalls
import ImportedProofs.Discv5ENRDecode.X86TraceSignature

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


theorem Paired.hash {src dst src' dst' : Val}
    (l : HashCall base layout a e sha keccak sw kw s t u src dst n one)
    (r : HashCall base layout a e sha keccak sw kw v w x src' dst' n two)
    (regs : s.regs = v.regs) (p : src = src') (q : dst = dst')
    (le : edgeTrace e layout t = callEvents base (localBase s) layout e)
    (re : edgeTrace e layout w = callEvents base (localBase v) layout e) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x := by
  have sp : localBase s = localBase v := by rw [localBase, localBase, regs]
  refine ⟨_, .hash l, ?_⟩
  rw [le, sp, ← re, l.same_events r regs p q]
  exact .hash r

theorem Paired.signature {left right : List Discv5.Copy.X86_64.Observation}
    (l : SignatureStep base layout a s t u off rows left)
    (r : SignatureStep base layout a v w x off rows right)
    (regs : s.regs = v.regs) (ls : ScanState s t a off wire rows) (rs : ScanState v w a off wire rows)
    (gl : TableRights s a) (gr : TableRights v a) (pc : t.rip = w.rip) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x := by
  refine .trans (.parent l.setup r.setup (trace994 ls rs gl gr pc (by rw [regs]) (by rw [regs])))
    (.copy l.call r.call ?_)
  rw [l.visible, r.visible]
  simp only [localBase, keyAddress, dataBase, signaturePtr, regs]

theorem Paired.content {m k : Cpu} {h j : List Discv5.RLPHeader.X86_64.Access}
    {left right : List Discv5.Copy.X86_64.Observation}
    (l : ContentStep base layout a s t m u off wire rows h left)
    (r : ContentStep base layout a v w k x off wire rows j right)
    (regs : s.regs = v.regs) (gl : TableRights s a) (gr : TableRights v a) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x := by
  have head := trace1020 l.state r.state gl gr (l.pc.trans r.pc.symm) (by rw [regs]) (by rw [regs])
  have sp : localBase s = localBase v := by rw [localBase, localBase, regs]
  have header : Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire (headerSetup t) m (headerSetup w) k := by
    refine ⟨_, .header l.header, ?_⟩
    rw [l.edge, sp, ← r.edge, l.header.same_events r.header regs l.regs r.regs l.args r.args]
    exact .header r.header
  refine .trans (.parent l.setup r.setup head) (.trans header (.trans
    (.parent l.suffix.setup r.suffix.setup ?_) (.copy l.suffix.call r.suffix.call ?_)))
  · rw [l.suffix.front, r.suffix.front, sp]
  · rw [l.suffix.visible, r.suffix.visible, sp]
    simp only [keyAddress, dataBase, workPtr, regs]

theorem SignedPath.pair
    (l : SignedPath base layout a sha keccak sw kw s off wire rows t u)
    (r : SignedPath base layout a sha keccak sw kw v off wire rows w x)
    (regs : s.regs = v.regs) (ls : ScanState s t a off wire rows) (rs : ScanState v w a off wire rows)
    (gl : TableRights s a) (gr : TableRights v a) (pc : t.rip = w.rip) :
    Paired base layout a pointAuth verifyAuth sha keccak sw kw s v extent off wire t u w x := by
  cases l with
  | run sig content digest =>
    cases r with
    | run sig' content' digest' =>
      refine .trans (.signature sig sig' regs ls rs gl gr pc)
        (.trans (.content content content' regs gl gr)
          (.trans (.parent digest.setup digest'.setup (digest.front.trans digest'.front.symm))
            (.hash digest.call digest'.call regs ?_ ?_ digest.edge digest'.edge)))
      · simp only [contentPtr, workPtr, regs]
      · simp only [digestPtr, workPtr, regs]

end Discv5.ENRDecode.X86_64
