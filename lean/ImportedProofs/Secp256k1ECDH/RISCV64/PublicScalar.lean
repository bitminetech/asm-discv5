import ImportedProofs.Secp256k1ECDH.RISCV64.PublicPeer

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.X25519.Invert.RISCV64 (Op observations observations_append execute)
open Secp256k1LiftX.RISCV64 (fragment_trace)
open Secp256k1PublicKey.RISCV64 (readScalar)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

open Crypto.X25519.Invert.RISCV64 (public_fragment scalar)

private def beforeBranch := ((compareCode ++ gateCode).take 23).map (fun op => Op.core (.core op))

private theorem compare_public {s t : CPU} (p : PublicFlow [30] s t) :
    observations ((compareCode ++ gateCode).map (fun op => Op.core (.core op))) s =
      observations ((compareCode ++ gateCode).map (fun op => Op.core (.core op))) t := by
  have body : (compareCode ++ gateCode).map (fun op => Op.core (.core op)) =
      beforeBranch ++ [scalar (.branch .eq 5 0 0x136) 4] := rfl
  obtain ⟨same, final⟩ :=
    public_fragment (ops := beforeBranch) (final := [30]) p (by decide +kernel)
  rw [body, observations_append, observations_append _ _ t, same]
  have last (u : CPU) : observations [scalar (.branch .eq 5 0 0x136) 4] u =
      [[Access.fetch u.pc 4]] := rfl
  rw [last, last, final.pc]

theorem scalar_public {s t : CPU} (pc : s.pc = t.pc)
    (key : s.reg 9 = t.reg 9) :
    observations scalarOps s = observations scalarOps t := by
  have same : PublicFlow [9] s t := ⟨pc, by simpa using key⟩
  have reads : observations ((readScalar 0).map Op.core) s =
      observations ((readScalar 0).map Op.core) t := fragment_trace same (by decide +kernel)
  have pair : PublicFlow [30] (atCompare s) (atCompare t) := by
    have l := read_scalar s
    have r := read_scalar t
    unfold atCompare
    constructor
    · rw [(order_address _).1, (order_address _).1, l.pc, r.pc, pc]
    · intro i hi
      simp only [List.mem_singleton] at hi
      subst i
      rw [(order_address _).2.1, (order_address _).2.1, l.pc, r.pc, pc]
  have cmp : observations ((compareCode ++ gateCode).map (fun op => Op.core (.core op))) (atCompare s) =
      observations ((compareCode ++ gateCode).map (fun op => Op.core (.core op))) (atCompare t) :=
    compare_public pair
  have after (u : CPU) : execute ((readScalar 0).map Op.core ++ readOrderAddress) u = atCompare u := by
    simp only [execute, atCompare, List.foldl_append, List.foldl_map, Op.step, Crypto.AES128CTR.RISCV64.runDecoded]
  have order : observations readOrderAddress (execute ((readScalar 0).map Op.core) s) =
      observations readOrderAddress (execute ((readScalar 0).map Op.core) t) := by
    have shape (u : CPU) : observations readOrderAddress (execute ((readScalar 0).map Op.core) u) =
        [[Access.fetch (u.pc + 296#64) 4], [.fetch (u.pc + 296#64 + 4#64) 4]] := by
      have eq : execute ((readScalar 0).map Op.core) u = Crypto.AES128CTR.RISCV64.runDecoded (readScalar 0) u := by
        simp only [execute, List.foldl_map, Op.step, Crypto.AES128CTR.RISCV64.runDecoded]
      rw [eq]
      generalize h : Crypto.AES128CTR.RISCV64.runDecoded (readScalar 0) u = v
      have addr := (read_scalar u).pc
      rw [h] at addr
      change [[Access.fetch v.pc 4], [.fetch (v.pc + 4#64) 4]] = _
      rw [addr]
    rw [shape, shape, pc]
  rw [scalarOps, observations_append, observations_append _ _ t, after, after, cmp,
    observations_append, observations_append _ _ t, reads, order]

end Discv5.Imported.Secp256k1ECDH.RISCV64
