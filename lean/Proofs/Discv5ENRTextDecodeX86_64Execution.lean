import Requirements.Discv5ENRTextDecodeX86_64

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

set_option maxRecDepth 10000

theorem replay_unique {base stop : Address} {s a b : Cpu} {xs ys : List Access}
    (left : Retires base s xs a) (right : Retires base s ys b)
    (endLeft : a.rip = stop) (endRight : b.rip = stop)
    (priorLeft : ∀ e ∈ xs, e.pc ≠ stop) (priorRight : ∀ e ∈ ys, e.pc ≠ stop) :
    a = b ∧ xs = ys := by
  induction left generalizing b ys with
  | done s =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next instr _ _ _ _ _ _ _ =>
      exact False.elim (priorRight (observe instr s) List.mem_cons_self endLeft)
  | next instr live fetched member model frame write rest ih =>
    rename_i s step final tail
    cases right with
    | done =>
      exact False.elim (priorLeft (observe instr s) List.mem_cons_self endRight)
    | next alt _ actual _ real _ _ more =>
      have sameInstr := Option.some.inj (fetched.symm.trans actual)
      subst alt
      have sameStep := model.symm.trans real
      cases sameStep
      obtain ⟨sameState,sameTrace⟩ := ih more endLeft endRight
        (fun e h => priorLeft e (List.mem_cons_of_mem _ h))
        (fun e h => priorRight e (List.mem_cons_of_mem _ h))
      exact ⟨sameState,congrArg (observe instr _ :: ·) sameTrace⟩

theorem Completed.unique {s a b : Cpu} {xs ys : List Access}
    (left : Completed s a xs) (right : Completed s b ys) : a = b ∧ xs = ys :=
  replay_unique left.1 right.1 left.2.1 right.2.1 left.2.2 right.2.2

private theorem image_len (base : Address) (mem : Mem) :
    (memoryImage base mem).length = byteImage.length := by simp [memoryImage]

private theorem decoded_at_start {s : Cpu} {base : Address} {i : Instr}
    (fetched : fetch base s = some i) : (s.rip-base).toNat < byteImage.length := by
  by_cases small : (s.rip-base).toNat < byteImage.length
  · exact small
  have large := Nat.le_of_not_gt small
  unfold fetch at fetched
  have drops : (memoryImage base s.mem).drop (s.rip-base).toNat = [] :=
    List.drop_eq_nil_of_le (by rw [image_len]; exact large)
  rw [drops] at fetched
  contradiction

private theorem relative_pc (s : Cpu) (base : Address) :
    base + BitVec.ofNat 64 (s.rip-base).toNat = s.rip := by
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_comm,BitVec.sub_add_cancel]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem loaded_decode_sites :
    ∀ j : Fin 329, ((decode (byteImage.drop j.val)).map (fun i => decide (j.val+i.len ≤ 329))).getD true = true := by
  decide +kernel

theorem fetch_extent {s : Cpu} {base : Address} {i : Instr}
    (codeValid : (Region.mk base byteImage.length).Valid) (loaded : ImageLoaded base s.mem)
    (fetched : fetch base s = some i) : span ⟨base,byteImage.length⟩ s.rip i.len := by
  have start := decoded_at_start fetched
  change (s.rip-base).toNat < 329 at start
  have bound := loaded_decode_sites ⟨(s.rip-base).toNat,start⟩
  unfold fetch at fetched
  rw [loaded] at fetched
  change ((decode (byteImage.drop (s.rip-base).toNat)).map _).getD true = true at bound
  rw [fetched] at bound
  have finish : (s.rip-base).toNat + i.len ≤ 329 := decide_eq_true_eq.mp bound
  intro j hit
  rw [← relative_pc s base,offset_add]
  exact offset_in codeValid (by change (s.rip-base).toNat+j < 329; omega)

private theorem instr_positive : ∀ i ∈ instructions, 0 < i.len := by decide +kernel

theorem replay_fetch_heads {s u t : Cpu} {xs : List Access}
    (entry : Entry s) (run : Retires s.rip u xs t) (e : Access) (seen : e ∈ xs) :
    (code s).Contains e.pc := by
  induction run with
  | done => contradiction
  | @next before after done tail instr _ fetched _ _ _ _ _ ih =>
    rcases List.mem_cons.mp seen with rfl | tail
    · change (code s).Contains before.rip
      rw [← relative_pc before s.rip]
      exact offset_in entry.codeExtent (decoded_at_start fetched)
    · exact ih tail

theorem Retires.positive {base : Address} {s t : Cpu} {xs : List Access}
    (run : Retires base s xs t) (e : Access) (seen : e ∈ xs) : 0 < e.length := by
  induction run with
  | done => contradiction
  | next instr _ _ member _ _ _ _ ih =>
    rcases List.mem_cons.mp seen with rfl | tail
    · exact instr_positive instr member
    · exact ih tail

theorem first_return {s t : Cpu} {xs : List Access} (entry : Entry s)
    (run : Retires s.rip s xs t) (stop : t.rip = continuation s) : Completed s t xs := by
  refine ⟨run,stop,?_⟩
  intro e hit pc
  exact entry.returnOutside (pc ▸ replay_fetch_heads entry run e hit)

end Discv5.ENRTextDecode.X86_64
