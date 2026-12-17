import ImportedProofs.Discv5NodesPack.Ref

namespace Discv5.NodesPack
open NodesSend (Request Record)

variable {r : Request} {k : Nat}

theorem maximal (r : Request) (x : Record) (xs : List Record)
    (eq : (rest r).records = x :: xs) :
    1000 < (packet r).body.length + x.bytes.length := by
  have h := (cut_spec 0 r.records (by decide)).2.2 x xs eq
  rw [Nat.zero_add] at h
  exact h

theorem unfold_groups (h : Ready r) (fuel : r.records.length ≤ k) :
    groups k r = packet r :: (if (rest r).records.isEmpty then [] else
      groups (k-1) (rest r)) := by
  cases k with
  | succ n => rfl
  | zero =>
    have empty : (rest r).records = [] := by
      by_contra no
      have := strict_progress h no
      omega
    simp [groups,empty]

theorem groups_unique (h : Ready r) (fuel : r.records.length ≤ k) :
    ∀ n, r.records.length ≤ n → groups k r = groups n r := by
  induction k generalizing r with
  | zero =>
    intro n hn
    have e : r.records = [] := List.length_eq_zero_iff.mp (by omega)
    have empty : (rest r).records = [] := by simp [rest,e,cut]
    rw [unfold_groups h fuel,unfold_groups h hn,empty]
    rfl
  | succ k ih =>
    intro n hn
    rw [unfold_groups h fuel,unfold_groups h hn]
    split
    · rfl
    · rename_i no
      have p := strict_progress h (by intro e; simp [e] at no)
      rw [Nat.add_sub_cancel,ih (rest_ready h) (by omega) (n-1) (by omega)]

theorem first_group (h : Ready r) :
    reference r = packet r :: (if (rest r).records.isEmpty then [] else reference (rest r)) := by
  unfold reference
  rw [unfold_groups h (Nat.le_refl _)]
  split
  · rfl
  · rename_i no
    have p := strict_progress h (by intro e; simp [e] at no)
    rw [groups_unique (rest_ready h) (by omega : (rest r).records.length ≤ r.records.length-1)
      _ (Nat.le_refl _)]

structure Plan (r : Request) (gs : List Request) : Prop where
  records : gs.flatMap Request.records = r.records
  bound : gs.length ≤ max 1 r.records.length
  positive : 0 < gs.length
  valid : ∀ g ∈ gs, NodesSend.Valid g ∧ g.stop ≤ r.stop ∧
    g.total = r.total ∧ g.source = r.source ∧ g.id = r.id

theorem plan (h : Ready r) : Plan r (reference r) := by
  suffices all : ∀ k, ∀ t : Request, Ready t → t.records.length ≤ k → Plan t (reference t) from
    all _ r h (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro t ht lim
    have e : t.records = [] := List.length_eq_zero_iff.mp (by omega)
    have valid := packet_valid ht
    have eq : packet t = t := by
      change {t with records := (cut 0 t.records).1} = t
      rw [e]
      change {t with records := []} = t
      rw [← e]
    rw [eq] at valid
    rw [empty_packet e]
    exact ⟨by simp,by simp,by simp,by simpa using valid⟩
  | succ k ih =>
    intro t ht lim
    have splitAt := split_packet t
    have len := congrArg List.length splitAt
    rw [List.length_append] at len
    have within : (packet t).stop ≤ t.stop := by
      change t.start + (packet t).records.length ≤ t.start + t.records.length
      omega
    have head := packet_valid ht
    rw [first_group ht]
    split
    · rename_i empty
      have none : (rest t).records = [] := List.isEmpty_iff.mp empty
      rw [none,List.append_nil] at splitAt
      exact ⟨by simpa using splitAt,by simp,by simp,fun g hg => by
        obtain rfl := List.mem_singleton.mp hg
        exact ⟨head,within,rfl,rfl,rfl⟩⟩
    · rename_i no
      have ne : (rest t).records ≠ [] := by intro e; simp [e] at no
      have p := strict_progress ht ne
      have tail := ih _ (rest_ready ht) (by omega)
      refine ⟨by rw [List.flatMap_cons,tail.records,splitAt],?_,by simp,?_⟩
      · have pos : 0 < (rest t).records.length := List.length_pos_iff.mpr ne
        have := tail.bound
        rw [List.length_cons]
        omega
      · intro g hg
        rcases List.mem_cons.mp hg with rfl|ok
        · exact ⟨head,within,rfl,rfl,rfl⟩
        · obtain ⟨v,b,u,s,i⟩ := tail.valid _ ok
          exact ⟨v,b.trans_eq (stop_eq t),u,s,i⟩

end Discv5.NodesPack
