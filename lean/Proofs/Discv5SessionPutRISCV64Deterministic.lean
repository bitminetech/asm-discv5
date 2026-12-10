import Proofs.Discv5SessionPutRISCV64Fetch
import Proofs.Discv5SessionPutRISCV64Lift
import Proofs.Discv5CopyRISCV64Contract

namespace Discv5.SessionPut.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site)

private abbrev FindSite := Discv5.LogDistance.RISCV64.Site
private abbrev LeafSite := Discv5.LoadBE.RISCV64.Site

private theorem same_site {α : Type} {all : List α} (offset : α → Nat)
    (distinct : (all.map offset).Nodup) {a b : α} (ha : a ∈ all) (hb : b ∈ all)
    (same : offset a = offset b) : a = b := by
  obtain ⟨i, hi, ai⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, bj⟩ := List.mem_iff_getElem.mp hb
  have pair := List.pairwise_iff_getElem.mp (List.pairwise_map.mp distinct)
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact False.elim (pair i j hi hj lt (by rw [ai, bj, same]))
  · subst j
    exact ai.symm.trans bj
  · exact False.elim (pair j i hj hi gt (by rw [ai, bj, same]))

private theorem parent_bound {site : Site} (h : site ∈ sites) : site.offset < 208 := by
  have bound := (geometry h).2.1
  change site.offset + 2 ≤ 204 at bound
  omega

private theorem find_bound {site : FindSite} (h : site ∈ Discv5.SessionFind.RISCV64.sites) :
    site.offset < 140 := by
  have all : ∀ site ∈ Discv5.SessionFind.RISCV64.sites, site.offset < 140 := by decide +kernel
  exact all site h

private theorem equal_bound {site : LeafSite} (h : site ∈ Discv5.Model.ByteEqual.RISCV64.sites) :
    site.offset < 36 := by
  have all : ∀ site ∈ Discv5.Model.ByteEqual.RISCV64.sites, site.offset < 36 := by decide +kernel
  exact all site h

private theorem offset_nat (base : Address) (i : Nat) (delta : Address)
    (bound : i < 2^64) (fits : delta.toNat + i < 2^64) :
    ((base + delta + BitVec.ofNat 64 i) - base).toNat = delta.toNat + i := by
  rw [BitVec.add_assoc, BitVec.add_comm base, BitVec.add_sub_cancel]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt fits]

private theorem parent_nat (base : Address) (i : Nat) (hi : i < 208) :
    ((base + BitVec.ofNat 64 i) - base).toNat = i := by
  simpa using offset_nat base i 0 (by omega) (by simp; omega)

private theorem find_nat (base : Address) (i : Nat) (hi : i < 140) :
    ((findTarget base + BitVec.ofNat 64 i) - base).toNat = (2^64 - 144) + i := by
  unfold findTarget
  rw [BitVec.sub_eq_add_neg base 144#64]
  exact offset_nat base i (-144#64) (by omega) (by change (2^64 - 144) + i < 2^64; omega)

private theorem equal_nat (base : Address) (i : Nat) (hi : i < 36) :
    ((Discv5.SessionFind.RISCV64.target (findTarget base) + BitVec.ofNat 64 i) - base).toNat =
      (2^64 - 6032) + i := by
  unfold Discv5.SessionFind.RISCV64.target findTarget
  rw [BitVec.sub_eq_add_neg (base - 144#64) 5888#64, BitVec.sub_eq_add_neg base 144#64, BitVec.add_assoc base]
  exact offset_nat base i (-6032#64) (by omega) (by change (2^64 - 6032) + i < 2^64; omega)

private theorem copy_nat (base : Address) (i : Nat) (hi : i < 20) :
    ((copyTarget base + BitVec.ofNat 64 i) - base).toNat = (2^64 - 6080) + i := by
  unfold copyTarget
  rw [BitVec.sub_eq_add_neg base 6080#64]
  exact offset_nat base i (-6080#64) (by omega) (by change (2^64 - 6080) + i < 2^64; omega)

private inductive InstructionStep (base : Address) : Machine → Access → Machine → Prop where
  | localCode {s t : Machine} (site : Site) (member : site ∈ sites)
      (loc : (base + BitVec.ofNat 64 site.offset - base).toNat = site.offset)
      (bounded : site.offset < 208)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t) :
      InstructionStep base s (observed s (base + BitVec.ofNat 64 site.offset) site) t
  | lookup {s t : Machine} (site : FindSite) (member : site ∈ Discv5.SessionFind.RISCV64.sites)
      (loc : (findTarget base + BitVec.ofNat 64 site.offset - base).toNat = (2^64 - 144) + site.offset)
      (bounded : site.offset < 140)
      (pc : s.regs.get? .PC = some (findTarget base + BitVec.ofNat 64 site.offset))
      (retired : (Discv5.SessionFind.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t) :
      InstructionStep base s
        (observe (findTarget base + BitVec.ofNat 64 site.offset) site
          (Discv5.SessionFind.RISCV64.effectiveAddress s site)) t
  | compare {s t : Machine} (site : LeafSite)
      (member : site ∈ Discv5.Model.ByteEqual.RISCV64.sites)
      (loc : (Discv5.SessionFind.RISCV64.target (findTarget base) + BitVec.ofNat 64 site.offset - base).toNat =
        (2^64 - 6032) + site.offset)
      (bounded : site.offset < 36)
      (pc : s.regs.get? .PC = some (Discv5.SessionFind.RISCV64.target (findTarget base) + BitVec.ofNat 64 site.offset))
      (retired : (Discv5.Model.ByteEqual.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t) :
      InstructionStep base s
        (Discv5.SessionFind.RISCV64.childAccess (Discv5.Model.ByteEqual.RISCV64.observe
          (Discv5.SessionFind.RISCV64.target (findTarget base)) site s)) t
  | copyCode {s t : Machine} (site : LeafSite) (member : site ∈ Discv5.Copy.RISCV64.sites)
      (loc : (copyTarget base + BitVec.ofNat 64 site.offset - base).toNat = (2^64 - 6080) + site.offset)
      (bounded : site.offset < 20)
      (pc : s.regs.get? .PC = some (copyTarget base + BitVec.ofNat 64 site.offset))
      (retired : (Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t) :
      InstructionStep base s
        (copyAccess (Discv5.Copy.RISCV64.observe (copyTarget base + BitVec.ofNat 64 site.offset) site
          (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s))) t

private theorem classified {base : Address} {s t : Machine} {e : Access}
    (step : NativeStep base s e t) : InstructionStep base s e t := by
  cases step with
  | parent site member pc _ _ retired =>
    exact .localCode site member (parent_nat _ _ (parent_bound member)) (parent_bound member) pc retired
  | find actual =>
    cases actual with
    | caller site member pc _ _ _ retired rest =>
      cases rest
      exact .lookup site member (find_nat _ _ (find_bound member)) (find_bound member) pc retired
    | callee site member pc _ _ _ retired rest =>
      cases rest
      exact .compare site member (equal_nat _ _ (equal_bound member)) (equal_bound member) pc retired
  | copy actual =>
    cases actual with
    | next site member pc _ _ retired _ rest =>
      cases rest
      exact .copyCode site member (copy_nat _ _ (Discv5.Copy.RISCV64.siteBound member))
        (Discv5.Copy.RISCV64.siteBound member) pc retired

theorem NativeStep.unique {base : Address} {s t u : Machine} {e f : Access}
    (left : NativeStep base s e t) (right : NativeStep base s f u) : e = f ∧ t = u := by
  have left := classified left
  have right := classified right
  cases left <;> rename_i a am al ab ap ar <;>
    cases right <;> rename_i b bm bl bb bp br
  all_goals
    have address := Option.some.inj (ap.symm.trans bp)
    have location := congrArg (fun addr : Address => (addr - base).toNat) address
    dsimp only at location
    rw [al, bl] at location
  all_goals first
    | omega
    | have offset : a.offset = b.offset := by omega
      have same := same_site (fun site => site.offset) (by decide +kernel) am bm offset
      subst b
      exact ⟨rfl, (EStateM.Result.ok.inj (ar.symm.trans br)).2⟩

theorem Replay.prefix {base stop : Address} {s t u : Machine} {events head : List Access}
    (complete : Replay base stop s events t) (returned : t.regs.get? .PC = some stop)
    (partialRun : Replay base stop s head u) :
    ∃ tail, events = head ++ tail ∧ Replay base stop u tail t := by
  induction complete generalizing u head with
  | done =>
    cases partialRun with
    | done => exact ⟨[], rfl, .done _⟩
    | next running => exact (running returned).elim
  | next running step rest ih =>
    cases partialRun with
    | done => exact ⟨_, rfl, .next running step rest⟩
    | next _ other tail =>
      obtain ⟨rfl, rfl⟩ := step.unique other
      obtain ⟨suffix, eq, run⟩ := ih returned tail
      exact ⟨suffix, congrArg (List.cons _) eq, run⟩

theorem Replay.unique {base stop : Address} {s t u : Machine} {a b : List Access}
    (left : Replay base stop s a t) (right : Replay base stop s b u)
    (lt : t.regs.get? .PC = some stop) (rt : u.regs.get? .PC = some stop) :
    a = b ∧ t = u := by
  obtain ⟨suffix, eq, run⟩ := left.prefix lt right
  cases run with
  | done => exact ⟨by simpa using eq, rfl⟩
  | next running => exact (running rt).elim

end Discv5.SessionPut.RISCV64
