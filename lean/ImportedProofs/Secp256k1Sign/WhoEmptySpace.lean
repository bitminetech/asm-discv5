import ImportedProofs.Secp256k1Sign.WhoEmpty

namespace Discv5.OnWhoareyou.Empty

open Crypto.Baseline (Address Region)
open PacketEncode (Architecture)
open SendMessage (Layout privateArea)
open RequestDispatch (Space)
open Reply (upper)

set_option maxRecDepth 38000
set_option maxHeartbeats 4400000

def code (q : Address) := 1048576 ≤ q.toNat

theorem before {r s : Region} (h : r.base.toNat + r.bytes ≤ s.base.toNat) :
    r.Disjoint s :=
  fun _ b => (Nat.not_lt_of_ge (h.trans b.2.1)) b.1.2

theorem after {r s : Region} (h : s.base.toNat + s.bytes ≤ r.base.toNat) :
    r.Disjoint s :=
  fun _ b => (Nat.not_lt_of_ge (h.trans b.1.1)) b.2.2

theorem beyond {q : Address} {r : Region} (hi : code q) (lo : r.base.toNat + r.bytes ≤ 1048576) :
    ¬r.Contains q :=
  fun h => (Nat.not_lt_of_ge (lo.trans hi)) h.2

def placement (a : Architecture) (nested : Bool) : Layout :=
  if nested then (forResend (input a)).layout else (input a).layout

theorem valid_space (a : Architecture) (n : Bool) :
    (placement a n).Valid (input a).send := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,before ?_,before ?_,before ?_,after ?_,after ?_,after ?_,?_,?_,?_,?_⟩
  all_goals try unfold PacketEncode.Layout.WellLocated Region.Valid
  all_goals try unfold Crypto.Reference.ByteList.WellFormed
  all_goals cases a <;> cases n <;> decide +kernel

theorem space (a : Architecture) (n : Bool) :
    Space (placement a n) (input a).send code := by
  refine ⟨?_,valid_space a n,?_,?_,?_⟩
  · cases n <;> rfl
  · cases a <;> cases n <;> decide +kernel
  · intro q h
    refine ⟨fun b => after ?_ q ⟨h,b⟩,fun b => after ?_ q ⟨h,b⟩,fun b => after ?_ q ⟨h,b⟩⟩
    all_goals cases a <;> cases n <;> decide +kernel
  · intro q h
    refine ⟨beyond h ?_,?_⟩
    · cases a <;> cases n <;> decide +kernel
    unfold privateArea
    refine not_or_intro (beyond h ?_) (not_or_intro (beyond h ?_) (not_or_intro (beyond h ?_) (beyond h ?_)))
    all_goals cases a <;> cases n <;> decide +kernel

theorem conditions (a : Architecture) : Conditions (input a) code :=
  ⟨valid a,counts a,space a false,space a true⟩

end Discv5.OnWhoareyou.Empty
