import Proofs.Discv5DeriveKeysX86_64Linked

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (read8_of_cell)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

open Crypto.X86_64 (Environment platformState ReportedAccess)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority LinkedExecution)
open Crypto.X86_64.FieldReplay (fetch)
open Discv5.Imported.Secp256k1ECDH.X86_64 (familyAt key_fetch_unique)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Copy.X86_64 (Observation observe)

variable {b : BorrowScope} {env : Environment b} {tick : Nat}

theorem narrow (rights : ScopedAuthority b a) (child : BorrowScope) :
    ScopedAuthority b (restrict child a) :=
  ⟨fun p hit => rights.read p hit.1, fun p hit => rights.write p hit.1,
    fun p hit => rights.exec p hit.1⟩

theorem key_safe {es : List Event} (rights : ScopedAuthority b a)
    (run : AtReturn layout s t a es) :
    Safe layout s a b (ecdhEntry layout s (opening s)) (linkedTrace es) t :=
  linked_safe run.run (narrow rights _) run.entry.entry.executable run.entry.entry.code
    .key (fun _ _ _ _ live known found form seen => .key live known found form seen)

theorem Wrapper.start (w : Wrapper layout s a) (rights : ScopedAuthority b a)
    {es : List Event} (run : AtReturn layout s t a es) :
    Safe layout s a b s (linkedTrace (X86_64.front layout s) ++ linkedTrace es) t :=
  (w.localSafe rights w.front w.image).append (key_safe rights run)

theorem Wrapper.staged (w : Wrapper layout s a) (rights : ScopedAuthority b a)
    (h : Active s t) (block : Setup) (pc : t.rip = s.rip + BitVec.ofNat 64 block.offset) :
    Safe layout s a b t (linkedTrace (dispatchTrace layout block t))
      (block.child layout s (block.prepare t)) :=
  w.localSafe rights (w.setup h block pc) (w.resident h.outside)

end Discv5.DeriveKeys.X86_64
