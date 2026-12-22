import ImportedProofs.Secp256k1Sign.WhoFindX86_64
import ImportedProofs.Secp256k1Sign.WhoOpenX86_64

namespace Discv5.OnWhoareyou.X86_64.Lookup

open X86
open Discv5.Baseline (Address)
open Discv5.RequestFind (requestsOffset)
open RequestFind.X86_64

set_option maxRecDepth 42000
set_option maxHeartbeats 2500000

variable {p q : RequestFind.X86_64.Authority} {i j : Input} {base sp back : Address}
  {s t u v : Cpu} {xs ys : List RequestFind.X86_64.Access}

variable {k : Nat}

theorem Ran.slot (h : Ran p base sp back i s t xs) :
    slotAddress (table s) k = OnWhoareyou.request i k := by
  rw [h.loan.table]
  exact slot_offset i k

theorem Ran.marker (h : Ran p base sp back i s t xs) (matchSlot : find i = some k) :
    t.mem.read (pointer i + 124#64) = (slots i k).marker := by
  have hk : k < RequestFind.slotCount := (hits matchSlot).2.1
  rw [pointer_slot matchSlot,← h.slot,← h.loan.reads.marker k hk]
  exact RequestFind.X86_64.Frame.marker h.loan.entry h.safe.2 hk

theorem Ran.test (l : LinkLayout) (start : Address) (h : Ran p base sp (start + 29) i s t xs)
    (canonicalExit : canonical (start + 593) = true) :
    let v := Crypto.ChaCha20.X86_64.execute (block l (.test .found)) t
    v.rip = start + (if pointer i = 0 then 593 else 38) ∧
      v.ms = none ∧ v.regs = t.regs ∧ v.mem = t.mem ∧ v.flags.df = t.flags.df := by
  have live : t.ms = none := h.abi.2.2.2.2.2.2.2.2.1.trans h.loan.entry.running
  rw [← h.result]
  exact found_check l t start live (h.abi.1.trans h.loan.back) canonicalExit

end Discv5.OnWhoareyou.X86_64.Lookup
