import ImportedProofs.Secp256k1ECDH.X86_64.PublicPeer

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem scalar_public {s t : Cpu} (pc : s.rip = t.rip)
    (key : s.regs.get .rbp = t.regs.get .rbp) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents scalarCode s = publicEvents scalarCode t := by
  have l := read_scalar s ls
  have r := read_scalar t lt
  have a := order_address (execute readScalar s) (l.live.trans ls)
  have b := order_address (execute readScalar t) (r.live.trans lt)
  have cmp := validation_public (a.pc.trans ((congrArg (· + 7#64)
    (l.pc.trans ((congrArg (· + 28#64) pc).trans r.pc.symm))).trans b.pc.symm))
    (by rw [a.table, b.table, l.pc, r.pc, pc]) (a.live.trans (l.live.trans ls)) (b.live.trans (r.live.trans lt))
  have adr : publicEvents [orderAddress] (execute readScalar s) =
      publicEvents [orderAddress] (execute readScalar t) := by
    change [((execute readScalar s).rip, orderAddress, [])] =
      [((execute readScalar t).rip, orderAddress, [])]
    rw [l.pc, r.pc, pc]
  rw [scalarCode, List.append_assoc (readScalar ++ _), publicEvents_append, publicEvents_append _ _ t,
    publicEvents_append, publicEvents_append _ _ t, read_scalar_public pc key ls lt, adr,
    execute_append, execute_append]
  exact congrArg (_ ++ ·) cmp

end Discv5.Imported.Secp256k1ECDH.X86_64
