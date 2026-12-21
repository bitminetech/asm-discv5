import ImportedProofs.Secp256k1Sign.InitStores
import ImportedProofs.Secp256k1Sign.InitHash

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open RecordBuild.Change (StateBytes Same)
open Action (littleByte)
open Discv5.Baseline (Address)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] Point.mul nodeId seed

def keyed (c : Config) (d : Fn) : StateBytes :=
  fun i => if i < 32 then octet c.key.toArray i
    else if i < 65 then octet (Point.mul d Point.generator).encodeCompressed.data (i-32)
    else if i < 72 then 0
    else if i < 104 then octet (nodeId d).toArray (i-72)
    else 0

def seeded (c : Config) (s : StateBytes) : StateBytes :=
  fun i => if 112 ≤ i ∧ i < 144 then octet (seed c.entropy).toArray (i-112) else s i

variable {c : Config} {d : Fn} {s t u : StateBytes}

theorem unseeded (h : Same s (limitFields (keyed c d) c)) :
    ∀ j < 32, s (112+j) = 0 := by
  intro j hj
  rw [h _ (by omega)]
  simp only [limitFields,put,keyed]
  repeat' rw [if_neg (by omega)]

theorem install_seed (h : Same s (limitFields (keyed c d) c))
    (data : ∀ j < 32, t (112+j) = octet (seed c.entropy).toArray j)
    (kept : ∀ i < 2096, i < 112 ∨ 144 ≤ i → t i = s i) :
    Same t (seeded c (limitFields (keyed c d) c)) := by
  intro i hi
  rw [seeded]
  split
  · simpa only [show 112 + (i-112) = i by omega] using data (i-112) (by omega)
  · exact (kept i hi (by omega)).trans (h i hi)

theorem all_fields (c : Config) (d : Fn) :
    Same (clockFields (seeded c (limitFields (keyed c d) c)) c)
      (start c d ByteArray.empty).fields := by
  intro i hi
  have v4 : clamp c.subnet4.toBitVec 32 = (min c.subnet4 32).toBitVec := clamp_eq _ 32
  have v6 : clamp c.subnet6.toBitVec 128 = (min c.subnet6 128).toBitVec := clamp_eq _ 128
  have ping : c.now.toBitVec + 1000 = (c.now + 1000).toBitVec := rfl
  have lan : flag c.limitLan.toBitVec = (start c d ByteArray.empty).limitLan.toBitVec := flag_eq _
  simp only [clockFields,seeded,limitFields,put,keyed,Node.fields,v4,v6,ping,lan]
  rcases lt_or_ge i 32 with h | h
  case' inr => rcases lt_or_ge i 65 with hx | hx
  case' inr => rcases lt_or_ge i 72 with hx | hx
  case' inr => rcases lt_or_ge i 104 with hx | hx
  case' inr => rcases lt_or_ge i 112 with hx | hx
  case' inr => rcases lt_or_ge i 144 with hx | hx
  case' inr => rcases lt_or_ge i 152 with hx | hx
  case' inr => rcases lt_or_ge i 160 with hx | hx
  case' inr => rcases lt_or_ge i 168 with hx | hx
  case' inr => rcases lt_or_ge i 2056 with hx | hx
  case' inr => rcases lt_or_ge i 2064 with hx | hx
  case' inr => rcases lt_or_ge i 2072 with hx | hx
  case' inr => rcases lt_or_ge i 2080 with hx | hx
  case' inr => rcases lt_or_ge i 2088 with hx | hx
  all_goals
    repeat' first | rw [if_neg (by omega)] | rw [if_pos (by omega)]
  all_goals first | rfl | (unfold nodeId; rfl)

theorem before_entries (h : Same u (clockFields (seeded c (limitFields (keyed c d) c)) c)) :
    Blank u (start c d ByteArray.empty).fields := by
  have full := h.trans (all_fields c d)
  refine ⟨full,?_⟩
  intro i lo hi
  rw [full _ (by omega),Node.fields]
  repeat' first | rw [if_neg (by omega)] | rw [if_pos (by omega)]

end Discv5.Init
