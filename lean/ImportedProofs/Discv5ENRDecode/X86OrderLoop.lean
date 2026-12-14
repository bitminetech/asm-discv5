import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86OrderCursor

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

variable {left right : List UInt8}
variable {base : Val} {layout : LinkLayout} {t : Cpu} {a : Authority}

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

theorem OrderInputs.loop {t : Cpu} (o : OrderInputs a t left right) (live : t.ms = none)
    (pc : t.rip = base + 353#64) (i : Nat) (fits : i ≤ left.length)
    (cursor : (t.regs.get .rcx).toNat = i)
    (image : loaded (chunks layout) base t) (code : CodeAuthority (chunks layout) base a) :
    ∃ seen u, Limited (14 * (left.length - i + 1)) (family base layout) a t seen u ∧
      seen = orderEvents base (t.regs.get .rdi) (t.regs.get .rsi) left right i ∧ OrderFrame t u ∧
      u.rip = if left.drop i < right.drop i then base + 402#64 else base + 1158#64 := by
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨code.code, code.separate⟩
  obtain ⟨_, v, ⟨first, widthCost⟩, width, f, rcx, here⟩ := order_widths live pc image code
  rw [cursor, o.prev, o.next] at here width
  by_cases inL : i < left.length
  · rw [if_pos inL] at here
    rw [List.drop_eq_getElem_cons inL]
    by_cases inR : i < right.length
    · rw [if_pos inR] at here
      rw [List.drop_eq_getElem_cons inR]
      obtain ⟨_, z, ⟨second, compareCost⟩, compareObs, g, result⟩ := (o.kept f).step f.live here i inL inR
        (by rw [rcx]; exact cursor) (first.keeps_code keep image) code
      have both := first.append second
      have frame := f.trans g
      by_cases eq : left[i] = right[i]
      · rw [if_pos eq] at result
        obtain ⟨_, u, ⟨tail, tailCost⟩, tailObs, h, endPC⟩ := OrderInputs.loop (o.kept frame) frame.live result.1
          (i + 1) (by omega) result.2 (both.keeps_code keep image) code
        refine ⟨_, u, ⟨both.append tail, by count_steps⟩, ?_, frame.trans h, ?_⟩
        · rw [orderEvents, dif_pos inL, dif_pos inR, width, compareObs, tailObs,
            f.prior, f.key, frame.prior, frame.key]
          simp only [if_pos eq]
        have no : ¬right[i] < right[i] := by change ¬right[i].toNat < right[i].toNat; omega
        simpa only [List.cons_lt_cons_iff, eq, no, true_and, false_or] using endPC
      · rw [if_neg eq] at result
        refine ⟨_, z, ⟨both, by count_steps⟩, ?_, frame, ?_⟩
        · rw [orderEvents, dif_pos inL, dif_pos inR, width, compareObs, f.prior, f.key]
          simp only [if_neg eq]
        simpa only [List.cons_lt_cons_iff, eq, false_and, or_false] using result
    · rw [if_neg inR] at here
      refine ⟨_, v, ⟨first, by count_steps⟩, ?_, f, ?_⟩
      · rw [orderEvents, dif_pos inL, dif_neg inR, width]
      rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt inR)]
      simpa using here
  · rw [if_neg inL] at here
    refine ⟨_, v, ⟨first, by count_steps⟩, ?_, f, ?_⟩
    · rw [orderEvents, dif_neg inL, width]
    have done : i = left.length := by omega
    rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt inL)]
    by_cases inR : i < right.length
    · rw [List.drop_eq_getElem_cons inR, if_pos (List.nil_lt_cons _ _)]
      exact here.trans (if_pos (by omega))
    · rw [List.drop_eq_nil_of_le (Nat.le_of_not_gt inR)]
      simpa [show ¬left.length < right.length by omega] using here
termination_by left.length - i

end Discv5.ENRDecode.X86_64
