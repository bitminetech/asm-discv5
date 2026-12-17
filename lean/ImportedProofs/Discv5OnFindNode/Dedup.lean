import ImportedProofs.Discv5OnFindNode.Flow

namespace Discv5.OnFindNode
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

def probes (v : Word) (n : Nat) : List Nat → List Op
  | [] => [.body (.probe n),.body (.insert n)]
  | d :: ds => .body (.probe n) :: .body (.compare n) ::
    if d = v.toNat then [] else .body .advance :: probes v (n+1) ds

def checkValue (ds : List Nat) (v : Word) : List Op :=
  .body .range :: if 256 < v.toNat then [] else
  .body (.capacity ds.length) :: if ds.length = 16 then [] else probes v 0 ds

theorem probes_bound (v : Word) (n : Nat) (ds : List Nat) :
    (probes v n ds).length ≤ 3 * ds.length + 2 := by
  induction ds generalizing n with
  | nil => simp [probes]
  | cons x xs ih =>
    have := ih (n+1)
    rw [probes]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem check_bound {ds : List Nat} (valid : Valid ds) (v : Word) :
    (checkValue ds v).length ≤ 52 := by
  have steps := probes_bound v 0 ds
  have := valid.size
  unfold checkValue
  repeat' split
  all_goals
    simp only [List.length_cons,List.length_nil]
    omega

variable {i : Input} {ds : List Nat} {v : Word}

theorem probe_path (j : Nat) (valid : Valid ds) (small : v.toNat ≤ 256) (room : ds.length < 16)
    (left right : List Nat) (splitAt : ds = left ++ right) (fresh : v.toNat ∉ left) :
    Path (Edge i) (.probe j ds v left.length) (probes v left.length right)
      (.inspect j (insert ds v.toNat)) := by
  induction right generalizing left with
  | nil =>
    rw [List.append_nil] at splitAt
    subst left
    have ok := insert_valid valid v.toNat
    rw [probes,insert,if_pos ⟨small,room,fresh⟩]
    rw [insert,if_pos ⟨small,room,fresh⟩] at ok
    exact .cons (.endProbe j ds v) (.single (.insert j ds v ok))
  | cons x xs ih =>
    have len : left.length < ds.length := by simp [splitAt]
    have here : ds[left.length]? = some x := by simp [splitAt]
    rw [probes]
    apply Path.cons (.probe j ds v left.length len)
    split
    · rename_i hit
      have mem : v.toNat ∈ ds := by simp [splitAt,hit]
      rw [insert,if_neg (fun h => h.2.2 mem)]
      exact .single (.duplicate j ds v left.length (by rw [here,hit]))
    · rename_i miss
      apply Path.cons (.other j ds v left.length (by simp [here,miss]))
      apply Path.cons (.advance j ds v left.length len)
      have tail := ih (left ++ [x]) (by simp [splitAt]) (by simp [fresh,Ne.symm miss])
      simpa only [List.length_append,List.length_cons,List.length_nil] using tail

theorem check_path (j : Nat) (valid : Valid ds) (v : Word) :
    Path (Edge i) (.range j ds v) (checkValue ds v) (.inspect j (insert ds v.toNat)) := by
  unfold checkValue
  split
  · rename_i high
    rw [insert,if_neg (fun h => Nat.not_le_of_gt high h.1)]
    exact .single (.high j ds v high)
  · rename_i low
    have small := Nat.le_of_not_gt low
    apply Path.cons (.low j ds v small)
    split
    · rename_i filled
      rw [insert,if_neg (fun h => Nat.ne_of_lt h.2.1 filled)]
      exact .single (.full j ds v filled)
    · rename_i openSlot
      have room : ds.length < 16 := Nat.lt_of_le_of_ne valid.size openSlot
      exact .cons (.space j ds v room) (probe_path j valid small room [] ds rfl (by simp))

end Discv5.OnFindNode
