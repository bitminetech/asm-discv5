import ImportedProofs.Discv5RandomX86_64.Path
import ImportedProofs.Discv5RandomX86_64.Permission
import ImportedProofs.Discv5ReseedX86_64.Access

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Discv5.Reseed.X86_64 (privateStack geometry access_subregion)

def Grant (scope : BorrowScope) (e : Event) : Prop :=
  CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)

theorem grant_event {scope : BorrowScope} {pc : Val} {i : Instr} {data : List DataAccess}
    (code : ∀ p, DataByte ⟨false,pc,i.len⟩ p → scope.protected p)
    (read : ∀ p, ObservedByte data false p → scope.protected p)
    (write : ∀ p, ObservedByte data true p → scope.exclusive p) :
    Grant scope (pc,i,data) :=
  ⟨fun p h => h.elim (code p) (read p), write, fun _ => id, fun _ => id⟩

theorem audited_cons {scope : BorrowScope} {e : Event} {rest : List Event}
    (eGrant : Grant scope e) (tail : Audited scope rest) : Audited scope (e :: rest) := by
  intro ev belongs
  rcases List.mem_cons.mp belongs with rfl | later
  · exact eGrant
  · exact tail ev later

theorem audited_append {scope : BorrowScope} {first second : List Event}
    (a : Audited scope first) (b : Audited scope second) : Audited scope (first ++ second) :=
  fun e member => (List.mem_append.mp member).elim (a e) (b e)

theorem fetched_byte {base d s i} (fetched : fetch base d s = some i)
    (valid : (program base).Valid) (p : Val)
    (inside : DataByte ⟨false,s.rip,i.len⟩ p) : (program base).Contains p := by
  unfold fetch at fetched
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp fetched
  obtain ⟨inst,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,bound,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp tail
  have identified : inst = i := Option.some.inj eq
  subst inst
  have fits : (s.rip-base).toNat + i.len ≤ extent := by
    by_contra no
    simp only [guard,no,if_false] at bound
    cases bound
  obtain ⟨j,within,whereAt⟩ := inside
  let off := (s.rip-base).toNat
  have atPC : s.rip = base + BitVec.ofNat 64 off :=
    (Crypto.ARM64.Imported.address_reconstruct base s.rip).symm
  rw [whereAt,atPC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply caller_region_contains_offset _ valid
  change off + j < extent
  change j < i.len at within
  omega

theorem grant_at {base sha d authority orig s i data}
    (entry : Entry base sha d orig authority)
    (found : fetch base d s = some i)
    (owned : Discv5.Reseed.X86_64.dataOwned (scope base sha orig) data) :
    Grant (scope base sha orig) (s.rip,i,data) :=
  grant_event (fun p h => Or.inl (Or.inl (fetched_byte found entry.programValid p h))) owned.1 owned.2

theorem stack_access {base sha d authority orig} (entry : Entry base sha d orig authority)
    (write : Bool) (off width : Nat) (fits : off + width ≤ 152) (p : Val)
    (inside : DataByte ⟨write,Discv5.Reseed.X86_64.locals orig + BitVec.ofNat 64 off,width⟩ p) :
    (privateStack orig).Contains p := by
  have geo := geometry orig entry.stackBelow
  exact geo.localInside.contained _ (access_subregion _ geo.localValid write off width fits p inside)

theorem wrapper_still_loaded {base sha d authority orig before after}
    (entry : Entry base sha d orig authority) (loaded : Loaded base d before)
    (frame : ∀ p, ¬(scope base sha orig).exclusive p → after.read p = before.read p) :
    Loaded base d after := by
  intro i hi
  have atCode : (program base).Contains (base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ entry.programValid i hi
  rw [frame _ (fun h => entry.separate _ h (Or.inl atCode))]
  exact loaded i hi

theorem sha_still_loaded {base sha d authority orig before after}
    (entry : Entry base sha d orig authority) (loaded : ImageLoaded sha before)
    (frame : ∀ p, ¬(scope base sha orig).exclusive p → after.read p = before.read p) :
    ImageLoaded sha after := by
  intro i hi
  have atCode : (imageRegion sha).Contains (sha + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ entry.shaValid i hi
  rw [frame _ (fun h => entry.separate _ h (Or.inr (Or.inl atCode)))]
  exact loaded i hi

theorem Path.frame {base d s out events} (path : Path base d s events out)
    {scope : BorrowScope} (audited : Audited scope events) (p : Val)
    (outside : ¬scope.exclusive p) : out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @cons start finish i events data live forward supported _ seen _ ih =>
    obtain ⟨effect, write, changed, _⟩ := effect_of i start start.mem data supported live forward seen
      (fun _ _ => rfl)
    have grant := audited _ List.mem_cons_self
    exact (ih (fun e h => audited e (List.mem_cons_of_mem _ h))).trans
      (changed.symm ▸ effect.frame _ _ (fun inside => outside (grant.2.1 _ (write _ inside))))

end Discv5.Random.X86_64
