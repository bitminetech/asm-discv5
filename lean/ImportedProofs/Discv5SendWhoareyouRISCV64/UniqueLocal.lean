import ImportedProofs.Discv5SendWhoareyouRISCV64.Observed

namespace Discv5.SendWhoareyou.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 850000

theorem Fetched.unique {m : RegisterMachine} {a b : Nat} {x y : instruction}
    (left : Fetched m a x) (right : Fetched m b y) : a = b ∧ x = y := by
  obtain ⟨bits, run, decode⟩ := left
  obtain ⟨other, step, parse⟩ := right
  have same := (EStateM.Result.ok.inj (run.symm.trans step)).1
  subst other
  obtain ⟨width, ast⟩ := Prod.mk.inj (Option.some.inj (decode.symm.trans parse))
  exact ⟨width, (EStateM.Result.ok.inj ast).1⟩

theorem visible_accesses {m : RegisterMachine} {s t : CPU}
    (a : RegistersAgree m s) (b : RegistersAgree m t)
    (op : Crypto.AES128CTR.RISCV64.Op) : op.accesses s = op.accesses t := by
  have pc := Option.some.inj (a.pc.symm.trans b.pc)
  have same (r : Reg) := Option.some.inj ((a.gprs r).symm.trans (b.gprs r))
  have scalar (i : Crypto.RISCV64.Op) : i.accesses s = i.accesses t := by
    cases i <;> simp only [Crypto.RISCV64.Op.accesses, same]
  have sha (i : Crypto.HMACSHA256.RISCV64.Op) : i.accesses s = i.accesses t := by
    cases i <;> simp only [Crypto.HMACSHA256.RISCV64.Op.accesses, pc, scalar]
  have chacha (i : Crypto.ChaCha20.RISCV64.Op) : i.accesses s = i.accesses t := by
    cases i <;> simp only [Crypto.ChaCha20.RISCV64.Op.accesses, pc, sha]
  have poly (i : Crypto.Poly1305.RISCV64.Op) : i.accesses s = i.accesses t := by
    cases i <;> simp only [Crypto.Poly1305.RISCV64.Op.accesses, pc, chacha]
  cases op <;> simp only [Crypto.AES128CTR.RISCV64.Op.accesses, pc, same, poly]

theorem ObservedPath.unique {initial : CPU} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {m n k : RegisterMachine} {peers : List (Option (PeerWrite layout ordinary))}
    {left right : List instruction} {a b : List (List Access)}
    (first : ObservedPath layout ordinary initial m peers left n a)
    (second : ObservedPath layout ordinary initial m peers right k b) : n = k ∧ a = b := by
  induction first generalizing right k b with
  | nil => cases second; exact ⟨rfl, rfl⟩
  | @cons before next final peer rest ast tail events s op view retired fetch decoded _ _ _ _ _ _ ih =>
    cases second with
    | @cons _ next' _ _ _ ast' _ _ t op' view' retired' fetch' decoded' _ _ _ _ _ later =>
      obtain ⟨_, eq⟩ := EStateM.Result.ok.inj (retired.symm.trans retired')
      subst next'
      obtain ⟨width, code⟩ := fetch.unique fetch'
      subst ast'
      rw [← width] at decoded'
      have same := Option.some.inj (decoded.symm.trans decoded')
      subst op'
      obtain ⟨last, traced⟩ := ih later
      exact ⟨last, congrArg₂ List.cons (visible_accesses view.regs view'.regs op) traced⟩

end Discv5.SendWhoareyou.RISCV64
